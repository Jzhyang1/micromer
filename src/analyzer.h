#pragma once
// Static checks over the typed AST, run after parsing and before anything executes.
//
// 1. Range analysis. Every int variable has an abstract value: a strided interval
//    (see bounds.h). It is flow-sensitive: assignments, `x in lo:hi`, and comparisons
//    narrow it; branches join; loops iterate to a fixpoint (widening to the declared
//    range). Arithmetic on two bounded values is checked: overflow, going below 0, or
//    dividing by a range that contains 0 is an error. Plain ints are bit sets and wrap.
//    A value stored into a bounded variable must provably lie in its range.
//
// 2. Pointers: see tanalyzer.h, which owns locations, loans and conversions.
//
// 3. Summaries. A function is effectless, conditionally effectless (no effects when a
//    conjunction of `param in lo:hi` / `*param in lo:hi` holds on entry), or effectful on globals
//    and/or the pointees of its pointer/array parameters. It also publishes what changing
//    data it reads (stateless = effectless and reads nothing that can change) and where
//    each pointer parameter may escape to (global, another parameter's pointee, return).
//    Callers use all of it: written pointees take the `ensures` exit range, escaping
//    arguments are treated as stored, borrowed ones only for the call.
//
// 4. Arrays. Every index must provably lie in 0:N-1. An array is one location whose value
//    is the join of all its elements, so writes to an element are weak updates. On top of
//    that, facts about `a[e]` for a stable index expression `e` (variables, constants,
//    arithmetic, calls of stateless functions) are kept until something in `e` or `a`
//    may change, so `if (a[k] < 9) a[k] = a[k] + 1;` checks.
#include <cmath>
#include <functional>
#include <map>
#include "tanalyzer.h"

class Analyzer : TAnalyzer {
public:
    explicit Analyzer(Program& p) : prog(p) {}

    // Analyzes the program, fills in each Function::summary, and returns diagnostics.
    std::vector<std::string> run() {
        for (auto& g : prog.globals) {
            declare(globalVars, globalKey(g->addr), g->type, g->name);
            for (const Leaf& l : leaves(g->type)) globalOwner[globalKey(g->addr) + (Key)l.off] = globalKey(g->addr);
        }
        size_t n = prog.funcs.size();
        sums.assign(n, Summary{});
        // Taken as declared: functions without a body (the builtin print does I/O), and those in
        // a .dmmr file that declare their effects.
        auto trusted = [&](size_t i) {
            const Function& f = prog.funcs[i];
            return !f.body || (f.type->effects && dangerous(f.line));
        };
        for (size_t i = 0; i < n; i++)
            if (trusted(i)) {
                if (prog.funcs[i].type->effects) sums[i] = *prog.funcs[i].type->effects;
                else sums[i].writeUnknown = true;
            }

        // Summaries depend on each other (and on themselves, through recursion): start from
        // "no effects" and re-summarize until nothing changes.
        quiet = 1;
        bool stable = false;
        for (int round = 0; round < 32 && !stable; round++) {
            stable = true;
            for (size_t i = 0; i < n; i++) {
                if (trusted(i)) continue;
                Summary s = summarize(i);
                if (!(s == sums[i])) sums[i] = s, stable = false;
            }
        }
        if (!stable)
            for (size_t i = 0; i < n; i++)
                if (!trusted(i)) sums[i] = topSummary(prog.funcs[i].type, true);
        quiet = 0;

        // Reporting pass, with the final summaries.
        fn = nullptr;
        vars.clear();
        State globalsInit;
        for (auto& g : prog.globals) exec(g.get(), globalsInit);
        for (size_t i = 0; i < n; i++) {
            const Function& f = prog.funcs[i];
            if (!f.body) continue;
            analyze(i, {});
            if (f.type->effects) // a definition must stay within its declared effects
                for (const std::string& u : uncovered(sums[i], *f.type->effects, f.type))
                    err(f.line, "'" + f.name + "' " + u + ", which its 'effects' don't allow");
        }
        for (size_t i = 0; i < n; i++) prog.funcs[i].summary = sums[i];
        return diags;
    }

    using TAnalyzer::describe;

private:
    Program& prog;

    // Evaluate without reporting (used to look at sub-expressions while refining).
    Val pure(const Expr* e, const State& s) {
        State t = s;
        Summary saved = eff;
        quiet++;
        Val v = eval(e, t);
        quiet--;
        eff = saved;
        return v;
    }

    // ----- functions -----

    // Pointer and array parameters refer to the caller's memory.
    static bool isRef(const TypeP& t) {
        return t->kind == Type::Array || (t->kind == Type::Ptr && t->base->kind != Type::Func);
    }

    void collectLocals(const Stmt* st) {
        if (!st) return;
        if (st->kind == SK::Decl) declare(vars, localKey(st->addr), st->type, st->name);
        for (auto& c : st->body) collectLocals(c.get());
        collectLocals(st->then.get());
        collectLocals(st->els.get());
    }

    // Analyzes function fi assuming `assume` holds on entry; returns its summary (without
    // conditions), or nullopt if the assumptions contradict the parameter types.
    std::optional<Summary> analyze(size_t fi, const std::vector<Cond>& assume) {
        fn = &prog.funcs[fi];
        vars.clear();
        eff = Summary{};
        State s;
        const TypeP& ft = fn->type;
        for (size_t i = 0; i < ft->params.size(); i++) {
            Key k = localKey(fn->paramOffsets[i]);
            const TypeP& pt = ft->params[i];
            declare(vars, k, pt, fn->paramNames[i]);
            if (pt->kind == Type::Int) s.vars[k].b = rangeOf(pt);
        }
        // Each pointer reachable from a parameter points to a location of its own.
        for (const RefSlot& r : refSlots(ft)) {
            Key pk = paramKey(r.id), holder = localKey(fn->paramOffsets[r.param]) + (Key)r.off;
            TypeP target = r.ptr->kind == Type::Array ? r.ptr : r.pointee;
            if (r.inArray) target = makeType(Type::Array, 0, r.pointee); // many pointees, joined
            std::string n = fn->paramNames[r.param] + r.path;
            declare(vars, pk, target, r.ptr->kind == Type::Array ? n : "*" + n);
            s.vars[holder] = Val{};
            s.vars[holder].p.targets.insert(pk);
            if (!r.inArray && r.ptr->kind == Type::Ptr && r.pointee->kind == Type::Int)
                s.vars[pk].b = rangeOf(r.pointee); // entry range
        }
        collectLocals(fn->body.get());
        for (const Cond& c : assume) {
            Key k = c.deref ? paramKey(slotId(c.param, 0)) : localKey(fn->paramOffsets[c.param]);
            auto m = meet(get(s, k).b, c.range);
            if (!m) return std::nullopt;
            s.vars[k].b = *m;
        }
        exec(fn->body.get(), s);
        if (s.live) checkExits(s, fn->body->endLine);
        return eff;
    }

    // On return, each writable pointee must be within its declared exit range.
    void checkExits(const State& s, int line) {
        const TypeP& ft = fn->type;
        for (size_t i = 0; i < ft->params.size(); i++) {
            const TypeP& pt = ft->params[i];
            if (pt->kind != Type::Ptr || pt->base->kind != Type::Int || !pt->base->comut) continue;
            Bound cur = get(s, paramKey(slotId(i, 0))).b, out = exitOf(ft, i);
            if (!cur.subsetOf(out))
                err(line, "on return *" + fn->paramNames[i] + " may be " + rangeStr(cur) + ", outside its exit range " +
                              rangeStr(out));
        }
    }

    void collectTests(const Expr* e, std::map<std::pair<size_t, bool>, std::vector<Bound>>& out) {
        if (!e) return;
        if (e->kind == EK::In) {
            const Expr* a = e->a.get();
            bool deref = a->kind == EK::Deref;
            const Expr* v = deref ? a->a.get() : a;
            if (v->kind == EK::Local)
                for (size_t i = 0; i < fn->paramOffsets.size(); i++) {
                    if (fn->paramOffsets[i] != v->value) continue;
                    const TypeP& pt = fn->type->params[i];
                    bool ok = deref ? pt->kind == Type::Ptr && pt->base->kind == Type::Int : pt->kind == Type::Int;
                    auto& list = out[{i, deref}];
                    if (ok && std::find(list.begin(), list.end(), e->test->range) == list.end())
                        list.push_back(e->test->range);
                }
        }
        collectTests(e->a.get(), out);
        collectTests(e->b.get(), out);
        for (auto& x : e->args) collectTests(x.get(), out);
    }
    void collectTests(const Stmt* st, std::map<std::pair<size_t, bool>, std::vector<Bound>>& out) {
        if (!st) return;
        collectTests(st->e.get(), out);
        for (auto& x : st->init) collectTests(x.e.get(), out);
        for (auto& c : st->body) collectTests(c.get(), out);
        collectTests(st->then.get(), out);
        collectTests(st->els.get(), out);
    }

    // Summary of fi, plus the weakest conjunction of `in` tests found on its parameters
    // under which it provably has no effects.
    Summary summarize(size_t fi) {
        Summary base = *analyze(fi, {});
        if (base.effectless()) return base;
        std::map<std::pair<size_t, bool>, std::vector<Bound>> cands;
        collectTests(prog.funcs[fi].body.get(), cands);
        std::vector<std::pair<std::pair<size_t, bool>, std::vector<Bound>>> slots;
        for (auto& c : cands) if (!c.second.empty()) slots.push_back(c);

        std::vector<Cond> best, cur;
        bool found = false;
        int budget = 256;
        auto better = [&]() {
            if (!found || cur.size() != best.size()) return !found || cur.size() < best.size();
            double a = 0, b = 0;
            for (auto& c : cur) a += std::log2(c.range.count());
            for (auto& c : best) b += std::log2(c.range.count());
            return a > b;
        };
        std::function<void(size_t)> search = [&](size_t i) {
            if (budget <= 0) return;
            if (i == slots.size()) {
                if (cur.empty()) return;
                budget--;
                auto r = analyze(fi, cur);
                if (r && r->effectless() && better()) best = cur, found = true;
                return;
            }
            search(i + 1); // leave this parameter unconstrained
            for (const Bound& b : slots[i].second) {
                cur.push_back({slots[i].first.first, slots[i].first.second, b});
                search(i + 1);
                cur.pop_back();
            }
        };
        quiet++;
        search(0);
        quiet--;
        if (found) base.conds = best;
        return base;
    }

    // ----- statements -----

    void exec(const Stmt* st, State& s) {
        if (!s.live) return;
        switch (st->kind) {
        case SK::Block:
            for (auto& c : st->body) {
                exec(c.get(), s);
                if (!s.live) break;
            }
            return;
        case SK::Decl: {
            Key k = st->global ? globalKey(st->addr) : localKey(st->addr);
            invalidate(s, k);
            Val v;
            if (st->type->kind == Type::Array || st->type->kind == Type::Struct) {
                aggregateInit(st, k, s);
                return;
            }
            if (st->e) {
                v = eval(st->e.get(), s);
                v = convert(v, st->e->type, st->type, Mode::Store, st->line, s, "initializer of '" + st->name + "'");
                if (st->global && st->type->kind == Type::Ptr) escape(v.p, Dest::Global, 0, st->line);
            } else if (st->type->kind == Type::Int) {
                v.b = Bound::single(0);
                if (!rangeOf(st->type).contains(0))
                    err(st->line, "'" + st->name + "' starts as 0, which is outside " + typeStr(st->type) +
                                      "; give it an initializer");
            }
            s.vars[k] = v;
            return;
        }
        case SK::Expr: eval(st->e.get(), s); return;
        case SK::If: {
            eval(st->e.get(), s);
            State t = refine(s, st->e.get(), true), f = refine(s, st->e.get(), false);
            exec(st->then.get(), t);
            if (st->els) exec(st->els.get(), f);
            s = join(t, f);
            return;
        }
        case SK::While: loop(st, s); return;
        case SK::Env: { // any one of the bodies may be the one that runs: check them all and join
            State out = s;
            out.live = false;
            for (auto& b : st->body) {
                State t = s;
                exec(b.get(), t);
                out = join(out, t);
            }
            s = out;
            return;
        }
        case SK::Asm: { // opaque (and only in trusted code): outputs may become anything their type allows
            for (auto& in : st->ins) eval(in.e.get(), s);
            for (auto& o : st->outs) {
                Val v;
                if (o.e->type->kind == Type::Int) v.b = rangeOf(o.e->type);
                else v.p.unknown = true;
                assign(addressOf(o.e.get(), s), o.e->type, v, o.e->type, s, st->line, "'asm' output");
            }
            if (std::find(st->clobbers.begin(), st->clobbers.end(), "memory") != st->clobbers.end()) {
                eff.writeUnknown = eff.readUnknown = true;
                clobber(s);
            }
            return;
        }
        case SK::Return: {
            if (st->e) {
                Val v = eval(st->e.get(), s);
                convert(v, st->e->type, fn->type->base, Mode::Borrow, st->line, s, "return value");
                if (fn->type->base->kind == Type::Ptr) {
                    escape(v.p, Dest::Return, 0, st->line);
                    for (Key k : v.p.targets) eff.retOther |= isGlobal(k);
                    eff.retOther |= v.p.unknown;
                }
            }
            checkExits(s, st->line);
            s.live = false;
            return;
        }
        }
    }

    // An array or struct declaration. Each location starts as the join of its initializers,
    // and of 0 if some of its elements have none; or as a copy of another struct.
    void aggregateInit(const Stmt* st, Key k, State& s) {
        std::vector<Leaf> ls = leaves(st->type);
        std::map<uint64_t, Val> vals;  // by leaf offset
        std::map<uint64_t, size_t> got;
        if (st->e) {
            PtrSet src = eval(st->e.get(), s).p;
            for (const Leaf& l : ls) {
                Val v = load(shift(src, l.off), l.type, s);
                vals[l.off] = convert(v, l.type, l.type, Mode::Store, st->line, s, "initializer of '" + st->name + "'");
                got[l.off] = l.count;
            }
        }
        for (const Init& in : st->init) {
            const Expr* x = in.e.get();
            bool plain = st->type->kind == Type::Array && st->type->base->kind != Type::Struct;
            std::string what = plain ? "element " + std::to_string(in.offset / sizeOf(in.type)) + " of '" + st->name + "'"
                                     : "initializer of '" + st->name + in.path + "'";
            Val v = convert(eval(x, s), x->type, in.type, Mode::Store, x->line, s, what);
            auto it = vals.find(in.leaf);
            vals[in.leaf] = it == vals.end() ? v : Val{::join(it->second.b, v.b), unite(it->second.p, v.p)};
            got[in.leaf]++;
        }
        for (const Leaf& l : ls) {
            Key lk = k + (Key)l.off;
            invalidate(s, lk);
            Val& v = vals[l.off];
            if (got[l.off] < l.count) { // some start as 0
                bool none = !got[l.off];
                Val zero;
                if (l.type->kind == Type::Int) {
                    zero.b = Bound::single(0);
                    std::string n = st->name + l.path;
                    while (n.size() > 2 && n.compare(n.size() - 2, 2, "[]") == 0) n.resize(n.size() - 2);
                    if (!rangeOf(l.type).contains(0))
                        err(st->line, !l.inArray ? "'" + n + "' starts as 0, which is outside " + typeStr(l.type) + "; give it an initializer"
                                                 : (none ? "the elements of '" : "the uninitialized elements of '") + n +
                                                       "' start as 0, which is outside " + typeStr(l.type) + "; initialize all " +
                                                       std::to_string(l.count) + " of them");
                }
                v = none ? zero : Val{::join(v.b, zero.b), v.p};
            }
            if (st->global && l.type->kind == Type::Ptr) escape(v.p, Dest::Global, 0, st->line);
            s.vars[lk] = v;
        }
    }

    void loop(const Stmt* st, State& s) {
        const Expr* c = st->e.get();
        State head = s;
        quiet++;
        for (int i = 0; i < 100; i++) {
            State cs = head;
            eval(c, cs);
            State body = refine(cs, c, true);
            exec(st->then.get(), body);
            State next = join(head, body);
            if (i >= 3) { // widen: anything still moving jumps to its invariant
                for (auto it = next.vars.begin(); it != next.vars.end();) {
                    auto old = head.vars.find(it->first);
                    if (old != head.vars.end() && cell(it->first)->kind == Type::Int && old->second.b != it->second.b)
                        it = next.vars.erase(it);
                    else ++it;
                }
                for (auto it = next.facts.begin(); it != next.facts.end();) {
                    auto old = head.facts.find(it->first);
                    if (old == head.facts.end() || !(old->second == it->second)) it = next.facts.erase(it);
                    else ++it;
                }
            }
            if (next == head) break;
            head = next;
        }
        quiet--;
        State cs = head; // one more pass over the fixpoint, this time reporting errors
        eval(c, cs);
        State body = refine(cs, c, true);
        exec(st->then.get(), body);
        s = refine(cs, c, false);
    }

    // ----- conditions -----

    // The location an lvalue expression denotes, if exactly one is known.
    std::optional<Key> lvalKey(const Expr* e, const State& s) {
        if (e->kind == EK::Local || e->kind == EK::Global) return keyOf(e);
        if (e->kind == EK::Deref || e->kind == EK::Member) {
            PtrSet p = pureAddr(e, s);
            Key t = p.targets.empty() ? 0 : *p.targets.begin();
            // Narrowing one element of an array would narrow them all, so arrays never qualify.
            if (p.targets.size() == 1 && !p.unknown && !isArray(t) && sameShape(var(t).type, e->type))
                return t;
        }
        return std::nullopt;
    }

    void narrow(State& s, const Expr* e, const Bound& b) {
        if (e->type->kind != Type::Int) return;
        if (!indexes(e).empty()) { // remembered for this element only
            if (auto fk = factKey(e, pureAddr(e, s))) s.facts[fk->first] = {b, indexRange(e, s), fk->second};
            return;
        }
        if (auto k = lvalKey(e, s)) s.vars[*k] = {b, {}};
    }

    static std::string negate(const std::string& op) {
        return op == "<" ? ">=" : op == "<=" ? ">" : op == ">" ? "<=" : op == ">=" ? "<" : op == "==" ? "!=" : "==";
    }

    // Narrow a and b so that `a op b` holds; false if it can't.
    static bool compareRefine(const std::string& op, Bound& a, Bound& b) {
        std::optional<Bound> na = a, nb = b;
        if (op == "<" || op == ">") {
            Bound &lo = op == "<" ? a : b, &hi = op == "<" ? b : a; // lo < hi
            if (hi.hi == 0 || lo.lo == UINT64_MAX) return false;
            auto nlo = clampHi(lo, hi.hi - 1), nhi = clampLo(hi, lo.lo + 1);
            if (!nlo || !nhi) return false;
            lo = *nlo, hi = *nhi;
            return true;
        }
        if (op == "<=" || op == ">=") {
            Bound &lo = op == "<=" ? a : b, &hi = op == "<=" ? b : a; // lo <= hi
            auto nlo = clampHi(lo, hi.hi), nhi = clampLo(hi, lo.lo);
            if (!nlo || !nhi) return false;
            lo = *nlo, hi = *nhi;
            return true;
        }
        if (op == "==") na = nb = meet(a, b);
        else { // !=
            if (b.isSingle()) na = without(a, b.lo);
            if (a.isSingle()) nb = without(b, a.lo);
        }
        if (!na || !nb) return false;
        a = *na, b = *nb;
        return true;
    }

    // The state after `c` evaluated to `truth`.
    State refine(const State& in, const Expr* c, bool truth) {
        if (!in.live) return in;
        State s = in;
        static const std::set<std::string> cmp = {"==", "!=", "<", "<=", ">", ">="};
        switch (c->kind) {
        case EK::Unary:
            if (c->op == "!") return refine(s, c->a.get(), !truth);
            break;
        case EK::And:
            if (truth) return refine(refine(s, c->a.get(), true), c->b.get(), true);
            return join(refine(s, c->a.get(), false), refine(refine(s, c->a.get(), true), c->b.get(), false));
        case EK::Or:
            if (!truth) return refine(refine(s, c->a.get(), false), c->b.get(), false);
            return join(refine(s, c->a.get(), true), refine(refine(s, c->a.get(), false), c->b.get(), true));
        case EK::In: {
            Bound v = pure(c->a.get(), s).b;
            const Bound& t = c->test->range;
            if (truth) {
                auto m = meet(v, t);
                if (!m) return dead();
                narrow(s, c->a.get(), *m);
            } else if (v.subsetOf(t)) {
                return dead();
            }
            return s;
        }
        case EK::Binary:
            if (cmp.count(c->op) && c->a->type->kind == Type::Int && c->b->type->kind == Type::Int) {
                Bound a = pure(c->a.get(), s).b, b = pure(c->b.get(), s).b;
                if (!compareRefine(truth ? c->op : negate(c->op), a, b)) return dead();
                narrow(s, c->a.get(), a);
                narrow(s, c->b.get(), b);
                return s;
            }
            break;
        default: break;
        }
        if (c->type->kind != Type::Int) return s;
        Bound v = pure(c, s).b; // plain truth test: c != 0
        if (truth) {
            auto n = clampLo(v, 1);
            if (!n) return dead();
            narrow(s, c, *n);
        } else {
            if (!v.contains(0)) return dead();
            narrow(s, c, Bound::single(0));
        }
        return s;
    }

    // ----- element facts -----

    // A canonical form of an index expression whose value can only change when one of
    // `deps` is written: constants, scalar variables, arithmetic, stateless calls.
    std::optional<std::string> canon(const Expr* e, std::set<Key>& deps) const {
        switch (e->kind) {
        case EK::Num: return "#" + std::to_string(e->value);
        case EK::Local:
        case EK::Global:
            if (e->type->kind != Type::Int) return std::nullopt;
            deps.insert(keyOf(e));
            return "v" + std::to_string(keyOf(e));
        case EK::Unary:
        case EK::Binary: {
            auto a = canon(e->a.get(), deps);
            auto b = e->b ? canon(e->b.get(), deps) : std::optional<std::string>("");
            if (!a || !b || e->type->kind != Type::Int) return std::nullopt;
            return "(" + e->op + " " + *a + " " + *b + ")";
        }
        case EK::Call: {
            const Expr* f = e->a.get();
            if (f->kind != EK::Func || !prog.funcs[f->value].body || !sums[f->value].stateless()) return std::nullopt;
            std::string r = "f" + std::to_string(f->value) + "(";
            for (auto& x : e->args) {
                auto c = x->type->kind == Type::Int ? canon(x.get(), deps) : std::nullopt;
                if (!c) return std::nullopt;
                r += *c + ",";
            }
            return r + ")";
        }
        default: return std::nullopt;
        }
    }

    // The indexing steps of an element expression like a[i], a[i].x or s.rows[i].v[j],
    // outermost first; empty if it isn't one.
    static std::vector<const Expr*> indexes(const Expr* e) {
        std::vector<const Expr*> r;
        for (; e->kind == EK::Index || e->kind == EK::Member; e = e->a.get())
            if (e->kind == EK::Index) r.push_back(e);
        return r;
    }
    // The values the index may have, when there is a single one (otherwise "anything", so
    // that no element can be told apart from another).
    Bound indexRange(const Expr* e, const State& s) {
        auto ix = indexes(e);
        return ix.size() == 1 ? pure(ix[0]->b.get(), s).b : Bound::full(8);
    }

    // The fact key of element expression e at location `at`, if the location is known and
    // every index is stable.
    std::optional<std::pair<FactKey, std::set<Key>>> factKey(const Expr* e, const PtrSet& at) const {
        auto ix = indexes(e);
        if (ix.empty() || at.targets.size() != 1 || at.unknown) return std::nullopt;
        std::set<Key> deps;
        std::string key;
        for (const Expr* i : ix) {
            auto c = canon(i->b.get(), deps);
            if (!c) return std::nullopt;
            key += "[" + *c + "]";
        }
        return std::make_pair(FactKey{*at.targets.begin(), key}, deps);
    }

    // a[i] = v, where arr is what a refers to: an assignment, except that facts about elements
    // that can't be a[i] survive, and a[i] itself is known to be v until something changes.
    Val storeElement(const Expr* l, const PtrSet& arr, Val v, const TypeP& from, State& s, int line) {
        Bound idx = indexRange(l, s);
        auto fk = factKey(l, arr);
        std::map<FactKey, Fact> keep;
        if (fk)
            for (auto& [k, f] : s.facts)
                if (k.first == fk->first.first && !meet(f.index, idx) && !f.deps.count(k.first)) keep[k] = f;
        v = assign(arr, l->type, v, from, s, line,
                   l->kind == EK::Index ? "assignment to an element of '" + l->a->name + "'" : "assignment to '" + l->name + "'");
        for (auto& kv : keep) s.facts.insert(kv);
        if (fk && l->type->kind == Type::Int) s.facts[fk->first] = {v.b, idx, fk->second};
        return v;
    }

    // ----- expressions -----

    Val eval(const Expr* e, State& s) {
        Val r;
        switch (e->kind) {
        case EK::Num: r.b = Bound::single(e->value); return r;
        case EK::Func:
            r.fn = (int)e->value; // its summary is checked against the pointer type it is converted to
            return r;
        case EK::Local:
        case EK::Global:
            if ((e->type->kind == Type::Array && !e->type->ref) || e->type->kind == Type::Struct) {
                r.p.targets.insert(keyOf(e)); // the aggregate itself; an array parameter holds a reference
                return r;
            }
            if (e->kind == EK::Global) read(s, keyOf(e));
            return get(s, keyOf(e));
        case EK::Deref:
        case EK::Index:
        case EK::Member: {
            PtrSet at = addressOf(e, s);
            if (e->type->kind == Type::Array || e->type->kind == Type::Struct) { // used by address
                r.p = at;
                return r;
            }
            Val v = load(at, e->type, s);
            if (auto fk = factKey(e, at)) {
                auto it = s.facts.find(fk->first);
                if (it != s.facts.end()) v.b = it->second.b;
            }
            return v;
        }
        case EK::AddrOf:
            r.p = addressOf(e->a.get(), s);
            return r;
        case EK::In: {
            Bound v = eval(e->a.get(), s).b;
            const Bound& t = e->test->range;
            r.b = v.subsetOf(t) ? Bound::single(1) : !meet(v, t) ? Bound::single(0) : boolean();
            return r;
        }
        case EK::And:
        case EK::Or: {
            bool isAnd = e->kind == EK::And;
            eval(e->a.get(), s);
            State rhs = refine(s, e->a.get(), isAnd); // b only runs if a didn't decide the result
            State skip = refine(s, e->a.get(), !isAnd);
            eval(e->b.get(), rhs);
            s = join(skip, rhs);
            r.b = boolean();
            return r;
        }
        case EK::Unary: {
            Val v = eval(e->a.get(), s);
            if (e->op == "!") {
                bool isInt = e->a->type->kind == Type::Int;
                r.b = !isInt ? boolean() : !v.b.contains(0) ? Bound::single(0) : v.b.isSingle() ? Bound::single(1) : boolean();
            } else if (e->type->kind != Type::Int) {
                r.p.unknown = true;
            } else if (v.b.isSingle()) {
                r.b = Bound::single(mask(e->op == "-" ? 0 - v.b.lo : ~v.b.lo, e->type->size));
            } else {
                r.b = Bound::full(e->type->size);
            }
            return r;
        }
        case EK::Binary: return binary(e, s);
        case EK::Assign: {
            const Expr* l = e->a.get();
            if (l->type->kind == Type::Struct) { // field by field, as stores
                PtrSet dst = addressOf(l, s), src = eval(e->b.get(), s).p;
                for (const Leaf& f : leaves(l->type)) {
                    Val v = load(shift(src, f.off), f.type, s);
                    assign(shift(dst, f.off), f.type, v, f.type, s, e->line, "copy into '" + l->name + f.path + "'");
                }
                r.p = dst;
                return r;
            }
            if (!indexes(l).empty()) { // same order as the interpreter: element address, then value
                PtrSet arr = addressOf(l, s);
                Val v = eval(e->b.get(), s);
                return storeElement(l, arr, v, e->b->type, s, e->line);
            }
            PtrSet p = addressOf(l, s);
            Val v = eval(e->b.get(), s);
            return assign(p, l->type, v, e->b->type, s, e->line,
                          l->kind == EK::Deref ? "store through pointer" : "assignment to '" + l->name + "'");
        }
        case EK::Call: return call(e, s);
        case EK::Atomic: return atomic(e, s);
        }
        return r;
    }

    // An atomic builtin (only in .dmmr code, which reports nothing and declares its effects).
    // Other threads may change an atomic at any time, so it and what it returns may be anything
    // its type allows. An acquiring operation may make other threads' writes visible: forget
    // what could have changed.
    Val atomic(const Expr* e, State& s) {
        auto any = [](const TypeP& t) {
            Val v;
            if (t->kind == Type::Int) v.b = rangeOf(t);
            else v.p.unknown = true;
            return v;
        };
        std::vector<Val> a;
        for (auto& x : e->args) a.push_back(eval(x.get(), s));
        if (!a.empty()) {
            const TypeP& t = e->args[0]->type->base;
            for (Key k : a[0].p.targets) read(s, k);
            eff.readUnknown |= a[0].p.unknown;
            if (e->op != "load") assign(a[0].p, t, any(t), t, s, e->line, "'" + e->op + "'");
            if (e->op == "cas") {
                const TypeP& x = e->args[1]->type->base;
                assign(a[1].p, x, any(x), x, s, e->line, "'cas' expected value");
            }
        }
        for (const std::string& o : e->orders)
            if (acquires(o)) {
                clobber(s);
                break;
            }
        return e->type->kind == Type::Void ? Val{} : any(e->type);
    }

    // What an lvalue denotes. For an array parameter, that is the caller's array.
    PtrSet addressOf(const Expr* e, State& s) {
        switch (e->kind) {
        case EK::Local:
        case EK::Global: {
            if (e->type->ref) return get(s, keyOf(e)).p;
            PtrSet p;
            p.targets.insert(keyOf(e));
            return p;
        }
        case EK::Deref: return eval(e->a.get(), s).p;
        case EK::Index: return element(e, s);
        case EK::Member: return shift(addressOf(e->a.get(), s), e->value);
        default: return eval(e, s).p;
        }
    }
    PtrSet pureAddr(const Expr* e, const State& s) {
        State t = s;
        Summary saved = eff;
        quiet++;
        PtrSet p = addressOf(e, t);
        quiet--;
        eff = saved;
        return p;
    }

    // a[i]: checks that i is in bounds and returns what the element may be part of.
    PtrSet element(const Expr* e, State& s) {
        PtrSet p = eval(e->a.get(), s).p;
        Bound i = eval(e->b.get(), s).b, ok = Bound::of(0, e->a->type->count - 1, 1);
        if (!i.subsetOf(ok))
            err(e->line, "index into '" + e->a->name + "' may be " + rangeStr(i) + ", outside " + rangeStr(ok) +
                             "; check it with 'in' or a comparison first");
        return p;
    }

    static Bound compare(const std::string& op, const Bound& a, const Bound& b) {
        int known = -1; // 1 true, 0 false, -1 unknown
        if (op == "<") known = a.hi < b.lo ? 1 : a.lo >= b.hi ? 0 : -1;
        else if (op == "<=") known = a.hi <= b.lo ? 1 : a.lo > b.hi ? 0 : -1;
        else if (op == ">") known = a.lo > b.hi ? 1 : a.hi <= b.lo ? 0 : -1;
        else if (op == ">=") known = a.lo >= b.hi ? 1 : a.hi < b.lo ? 0 : -1;
        else {
            known = a.isSingle() && b.isSingle() && a.lo == b.lo ? 1 : !meet(a, b) ? 0 : -1;
            if (op == "!=" && known >= 0) known = !known;
        }
        return known < 0 ? boolean() : Bound::single(known);
    }

    Val binary(const Expr* e, State& s) {
        static const std::set<std::string> cmp = {"==", "!=", "<", "<=", ">", ">="};
        static const std::set<std::string> numeric = {"+", "-", "*", "/", "%"};
        Val a = eval(e->a.get(), s), b = eval(e->b.get(), s), r;
        const std::string& op = e->op;
        bool pa = e->a->type->kind == Type::Ptr, pb = e->b->type->kind == Type::Ptr;
        if (pa || pb) { // only comparisons
            r.b = boolean();
            return r;
        }
        int size = e->type->size;
        if (cmp.count(op)) {
            r.b = compare(op, a.b, b.b);
        } else if (numeric.count(op)) {
            Arith res = arith(op, a.b, b.b, size);
            if (e->type->bounded && !res.err.empty())
                err(e->line, intName(e->a->type->size) + ":" + rangeStr(a.b) + " " + op + " " + intName(e->b->type->size) +
                                 ":" + rangeStr(b.b) + " " + res.err);
            r.b = res.err.empty() ? res.b : Bound::full(size); // plain ints just wrap
        } else if (a.b.isSingle() && b.b.isSingle()) {
            uint64_t x = a.b.lo, y = b.b.lo;
            uint64_t v = op == "&" ? x & y : op == "|" ? x | y : op == "^" ? x ^ y : op == "<<" ? x << (y & 63) : x >> (y & 63);
            r.b = Bound::single(mask(v, size));
        } else if (op == "&") {
            r.b = Bound::of(0, std::min(a.b.hi, b.b.hi), 1);
        } else if (op == ">>") {
            r.b = Bound::of(0, a.b.hi, 1);
        } else {
            r.b = Bound::full(size);
        }
        return r;
    }

    // Does each condition of a conditionally-effectless callee hold for these arguments?
    bool satisfied(const std::vector<Cond>& conds, const std::vector<Val>& args, const TypeP& ft, const State& s) {
        for (const Cond& c : conds) {
            const Val& a = args[c.param];
            if (!c.deref) {
                if (!a.b.subsetOf(c.range)) return false;
            } else {
                if (a.p.unknown || a.p.targets.empty()) return false;
                Summary saved = eff; // only a question; the callee's own reads are added separately
                bool ok = load(a.p, ft->params[c.param]->base, s).b.subsetOf(c.range);
                eff = saved;
                if (!ok) return false;
            }
        }
        return true;
    }

    Val call(const Expr* e, State& s) {
        const Expr* callee = e->a.get();
        const TypeP& ft = callee->type->base;
        int idx = -1;
        if (callee->kind == EK::Func) idx = (int)callee->value;
        else eval(callee, s);
        std::string fname = idx >= 0 ? "'" + prog.funcs[idx].name + "'" : "function pointer";
        Summary sum = idx >= 0 ? sums[idx] : ft->effects ? *ft->effects : topSummary(ft);
        auto mode = [&](size_t slot) { // escaping = stored
            auto esc = sum.escapes.find(slot);
            return esc != sum.escapes.end() && esc->second.any() ? Mode::Store : Mode::Borrow;
        };

        std::vector<Val> args;
        for (auto& a : e->args) args.push_back(eval(a.get(), s));
        std::map<size_t, PtrSet> fieldPtrs; // pointer fields of struct arguments, by slot
        for (size_t i = 0; i < args.size(); i++) {
            const TypeP& pt = ft->params[i];
            std::string what = "argument " + std::to_string(i + 1) + " of " + fname;
            if (pt->kind != Type::Struct) {
                std::optional<Bound> view; // what the callee may write through it, by its contract
                if (pt->kind == Type::Ptr && pt->base->kind == Type::Int) view = viewOf(ft, i);
                args[i] = convert(args[i], e->args[i]->type, pt, mode(slotId(i, 0)), e->line, s, what, view ? &*view : nullptr);
                continue;
            }
            for (const Leaf& l : leaves(pt)) { // a copy: each field is converted on its own
                Val v = load(shift(args[i].p, l.off), l.type, s);
                v = convert(v, l.type, l.type, mode(slotId(i, l.off)), e->line, s, "field '" + l.path.substr(1) + "' of " + what);
                if (l.type->kind == Type::Ptr) fieldPtrs[slotId(i, l.off)] = v.p;
            }
        }

        // What each RefSlot of the callee points to at this call.
        struct Arg {
            RefSlot r;
            PtrSet p;
            std::string label;
        };
        std::map<size_t, Arg> slots;
        for (const RefSlot& r : refSlots(ft)) {
            std::string n = std::to_string(r.param + 1);
            slots[r.id] = {r, r.path.empty() ? args[r.param].p : fieldPtrs[r.id],
                           r.path.empty() ? "argument " + n : "field '" + r.path.substr(1) + "' of argument " + n};
        }

        // Each argument borrows what it points to for the call. A writable borrow conflicts with
        // any other borrow of the same location; a frozen borrow of a mutable global, with a
        // callee that may write globals.
        std::multimap<Key, const Arg*> borrows;
        for (auto& [id, a] : slots)
            for (Key k : coverKeys(a.p, a.r.pointee)) {
                for (auto [it, end] = borrows.equal_range(k); it != end; ++it) {
                    const Arg& b = *it->second;
                    if (!a.r.pointee->comut && !b.r.pointee->comut) continue;
                    bool plain = a.r.path.empty() && b.r.path.empty();
                    err(e->line, (plain ? "arguments " + std::to_string(b.r.param + 1) + " and " + std::to_string(a.r.param + 1)
                                        : b.label + " and " + a.label) +
                                     " of " + fname + " may both point to " + nameOf(k) +
                                     "; a writable pointer argument must not alias another argument");
                }
                if (!a.r.pointee->mut && isGlobal(k) && !stable(s, k) && sum.writesGlobal(globalAddr(k)))
                    err(e->line, a.label + " of " + fname + " freezes mutable global " + nameOf(k) + ", but " + fname +
                                     " may write it");
                borrows.insert({k, &a});
            }

        // Reads are published whether or not the call has effects.
        eff.readGlobals.insert(sum.readGlobals.begin(), sum.readGlobals.end());
        eff.readUnknown |= sum.readUnknown;
        for (size_t j : sum.readParams) {
            const Arg& a = slots.at(j);
            for (Key t : coverKeys(a.p, a.r.pointee)) read(s, t);
            eff.readUnknown |= a.p.unknown;
        }

        // Escapes: the callee keeps a pointer it was given somewhere.
        Val r;
        const TypeP& ret = ft->base;
        if (ret->kind == Type::Ptr) r.p.unknown = sum.retOther;
        for (auto& [i, esc] : sum.escapes) {
            const PtrSet& p = slots.at(i).p;
            if (esc.global) escape(p, Dest::Global, 0, e->line);
            for (size_t j : esc.into) escapeInto(s, p, slots.at(j).p, e->line);
            if (esc.ret) r.p = unite(r.p, p);
        }

        Summary site = sum; // the callee's effects at this call site
        if (sum.effectless() || (!sum.conds.empty() && satisfied(sum.conds, args, ft, s))) site.writeGlobals.clear(), site.writeUnknown = false, site.params.clear();
        if (site.writesGlobals()) {
            eff.writeGlobals.insert(site.writeGlobals.begin(), site.writeGlobals.end());
            eff.writeUnknown |= site.writeUnknown;
            clobber(s);
        }
        for (size_t j : site.params) {
            const Arg& a = slots.at(j);
            const PtrSet& p = a.p;
            bool strong = !a.r.inArray && p.targets.size() == 1 && !p.unknown && !isArray(*p.targets.begin());
            for (Key target : p.targets)
                for (auto& [t, lt] : cover(target, a.r.pointee)) {
                    if (!lt->comut) continue; // a field that isn't 'mut' can't have changed
                    Val out; // what the callee guarantees on return
                    if (lt->kind == Type::Int) out.b = a.r.path.empty() && a.r.pointee->kind == Type::Int ? exitOf(ft, a.r.param) : rangeOf(lt);
                    else out.p.unknown = true;
                    write(s, t, lt, out, strong && !isArray(t), e->line, true);
                }
            if (p.unknown) {
                eff.writeUnknown = true;
                clobber(s);
            }
        }
        if (ret->kind == Type::Int) r.b = rangeOf(ret);
        return r;
    }
};
