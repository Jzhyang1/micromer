#pragma once
// Static checks over the typed AST, run after parsing and before anything executes.
//
// 1. Range analysis. Every int variable has an abstract value: a strided interval
//    (see bounds.h). It is flow-sensitive: assignments, `x in T`, and comparisons
//    narrow it; branches join; loops iterate to a fixpoint (widening to the declared
//    range). Arithmetic on two bounded values is checked: overflow, going below 0, or
//    dividing by a range that contains 0 is an error. Plain ints are bit sets and wrap.
//    A value stored into a bounded variable must provably lie in its range.
//
// 2. Pointers. A pointee is frozen (`T*`), a read-only view of changing data (`T mut*`),
//    or a writable view (`T comut*`). A pointer's pointee range must be at least as
//    restrictive as every variable it may point to, and the variable's current value must
//    already be inside it. A stored writable pointer pins the variable: every later write
//    must fit the pointer's range. A frozen pointer freezes the variable: it needs no
//    stored writable pointers to it, and it can't be written again (for the rest of its
//    life if the pointer is stored, or for the duration of a call it's borrowed by).
//
// 3. Summaries. A function is effectless, conditionally effectless (no effects when a
//    conjunction of `param in T` / `*param in T` holds on entry), or effectful on globals
//    and/or the pointees of its pointer/array parameters. It also publishes what changing
//    data it reads (stateless = effectless and reads nothing that can change) and where
//    each pointer parameter may escape to (global, another parameter's pointee, return).
//    Callers use all of it: written pointees take the declared exit range, escaping
//    arguments are treated as stored, borrowed ones only for the call.
//
// 4. Arrays. Every index must provably lie in 0:N-1. An array is one location whose value
//    is the join of all its elements, so writes to an element are weak updates. On top of
//    that, facts about `a[e]` for a stable index expression `e` (variables, constants,
//    arithmetic, calls of stateless functions) are kept until something in `e` or `a`
//    may change, so `if (a[k] < 9) a[k] = a[k] + 1;` checks.
//
// 5. Structs. Every scalar field is a location of its own, keyed by its variable's key plus
//    the field's offset, so fields are narrowed and updated like variables. A pointer to a
//    struct targets the struct's key; converting it checks (pins, freezes) every field.
//    In an array of structs, each field is one location joined over all elements.
#include <cmath>
#include <functional>
#include <map>
#include "ast.h"

class Analyzer {
public:
    explicit Analyzer(Program& p) : prog(p) {}

    // Analyzes the program, fills in each Function::summary, and returns diagnostics.
    std::vector<std::string> run() {
        for (auto& g : prog.globals) declare(globalVars, globalKey(g->addr), g->type, g->name);
        size_t n = prog.funcs.size();
        sums.assign(n, Summary{});
        for (size_t i = 0; i < n; i++)
            if (!prog.funcs[i].body) sums[i].global = true; // builtin print does I/O

        // Summaries depend on each other (and on themselves, through recursion): start from
        // "no effects" and re-summarize until nothing changes.
        quiet = 1;
        bool stable = false;
        for (int round = 0; round < 32 && !stable; round++) {
            stable = true;
            for (size_t i = 0; i < n; i++) {
                if (!prog.funcs[i].body) continue;
                Summary s = summarize(i);
                if (!(s == sums[i])) sums[i] = s, stable = false;
            }
        }
        if (!stable)
            for (size_t i = 0; i < n; i++)
                if (prog.funcs[i].body) sums[i] = topSummary(prog.funcs[i].type, true);
        quiet = 0;

        // Reporting pass, with the final summaries.
        fn = nullptr;
        vars.clear();
        State globalsInit;
        for (auto& g : prog.globals) exec(g.get(), globalsInit);
        for (size_t i = 0; i < n; i++)
            if (prog.funcs[i].body) analyze(i, {});
        for (size_t i = 0; i < n; i++) prog.funcs[i].summary = sums[i];
        return diags;
    }

    // Human-readable published summary of one function.
    static std::string describe(const Program& prog, const Function& f) {
        std::string out = f.name + "(";
        for (size_t i = 0; i < f.type->params.size(); i++)
            out += (i ? ", " : "") + typeStr(f.type->params[i]) + (f.paramNames[i].empty() ? "" : " " + f.paramNames[i]);
        out += ") -> " + typeStr(f.type->base) + ": ";
        const Summary& s = f.summary;
        auto param = [&](size_t slot) { return slotLabel(f, slot); };
        auto list = [](const std::vector<std::string>& xs) {
            std::string r;
            for (auto& x : xs) r += (r.empty() ? "" : ", ") + x;
            return r;
        };
        std::vector<std::string> writes, reads, parts;
        if (s.global) writes.push_back("global");
        for (size_t p : s.params) writes.push_back(param(p));
        for (uint64_t a : s.readGlobals)
            for (auto& g : prog.globals) if (g->addr == a) reads.push_back(g->name);
        for (size_t p : s.readParams) reads.push_back(param(p));
        if (s.readUnknown) reads.push_back("unknown memory");

        if (s.stateless()) parts.push_back("stateless");
        else if (s.effectless()) parts.push_back("effectless");
        else if (s.conds.empty()) parts.push_back("effectful, writes " + list(writes));
        else {
            std::string c = "effectless if ";
            for (size_t i = 0; i < s.conds.size(); i++) {
                const Cond& cd = s.conds[i];
                TypeP pt = f.type->params[cd.param];
                int size = cd.deref ? pt->base->size : pt->size;
                c += (i ? " && " : "") + std::string(cd.deref ? "*" : "") + f.paramNames[cd.param] + " in " + intName(size) +
                     ":" + rangeStr(cd.range);
            }
            parts.push_back(c + ", otherwise writes " + list(writes));
        }
        if (!reads.empty()) parts.push_back("reads " + list(reads));
        for (auto& [p, e] : s.escapes) {
            std::vector<std::string> to;
            if (e.global) to.push_back("global");
            for (size_t q : e.into) to.push_back(param(q));
            if (e.ret) to.push_back("return");
            parts.push_back(slotLabel(f, p, false) + " escapes to " + list(to));
        }
        std::string r;
        for (auto& p : parts) r += (r.empty() ? "" : "; ") + p;
        return out + r;
    }

private:
    // How a summary names RefSlot `slot`: what it points to (`*p`, `a[]`, `*s.next`), or the
    // pointer itself (`p`, `s.next`).
    static std::string slotLabel(const Function& f, size_t slot, bool pointee = true) {
        for (const RefSlot& r : refSlots(f.type)) {
            if (r.id != slot) continue;
            std::string n = (f.paramNames[r.param].empty() ? "#" + std::to_string(r.param + 1) : f.paramNames[r.param]) + r.path;
            if (r.ptr->kind == Type::Array) return pointee ? n + "[]" : n;
            return pointee ? "*" + n : n;
        }
        return "?";
    }

    // Abstract memory locations: the current function's locals (by frame offset),
    // globals (by address), and the pointee of each pointer/array parameter. A struct field
    // is its variable's key plus the field's offset (so a struct shares its key with its
    // first field; the pointer's type tells them apart).
    using Key = int64_t;
    static constexpr Key GLOBAL = Key(1) << 40, PARAM = Key(2) << 40;
    static constexpr int PARAM_SHIFT = 24; // room for field offsets within a parameter's pointee
    static Key localKey(uint64_t off) { return (Key)off; }
    static Key globalKey(uint64_t addr) { return GLOBAL + (Key)addr; }
    static Key paramKey(size_t slot) { return PARAM + ((Key)slot << PARAM_SHIFT); } // the pointee of RefSlot `slot`
    static bool isGlobal(Key k) { return k >= GLOBAL && k < PARAM; }
    static bool isParam(Key k) { return k >= PARAM; }
    static bool isLocal(Key k) { return k < GLOBAL; }
    static size_t slotOf(Key k) { return (size_t)((k - PARAM) >> PARAM_SHIFT); }

    struct Var {
        TypeP type;
        std::string name;
    };
    struct PtrSet { // what a pointer may point to
        std::set<Key> targets;
        bool unknown = false; // possibly something not in targets
        bool operator==(const PtrSet& o) const { return targets == o.targets && unknown == o.unknown; }
    };
    struct Val { // abstract value: `b` for ints, `p` for pointers
        Bound b;
        PtrSet p;
        bool operator==(const Val& o) const { return b == o.b && p == o.p; }
    };
    struct Fact { // a[e] is in `b`, while nothing in `deps` (or a) changes
        Bound b;
        Bound index; // the values e may have
        std::set<Key> deps;
        bool operator==(const Fact& o) const { return b == o.b && index == o.index && deps == o.deps; }
    };
    using FactKey = std::pair<Key, std::string>; // array location, canonical index expression
    struct State {
        bool live = true;              // false: unreachable
        std::map<Key, Val> vars;       // absent: anything its invariant allows
        std::map<Key, Bound> pins;     // ranges narrowed by stored pointers
        std::set<Key> mutPins;         // has a stored writable pointer: the pin can't change
        std::set<Key> escaped;         // address stored somewhere
        std::set<Key> frozen;          // a stored frozen pointer to it exists: never written again
        std::map<FactKey, Fact> facts;
        bool operator==(const State& o) const {
            return live == o.live && vars == o.vars && pins == o.pins && mutPins == o.mutPins && escaped == o.escaped &&
                   frozen == o.frozen && facts == o.facts;
        }
    };
    // How a pointer is being converted: Borrow is for the duration of a call; Store keeps the
    // pointer around.
    enum class Mode { Store, Borrow };

    Program& prog;
    std::map<Key, Var> globalVars, vars; // vars: the current function's locals and params
    std::vector<Summary> sums;
    Summary eff;                         // summary of the function being analyzed
    const Function* fn = nullptr;
    int quiet = 0;
    std::vector<std::string> diags;
    std::set<std::string> seen;

    // ----- helpers -----

    void err(int line, const std::string& msg) {
        if (quiet || dangerous(line)) return; // a .dmmr file is trusted
        std::string m = lineStr(line) + ": " + msg;
        if (seen.insert(m).second) diags.push_back(m);
    }

    const Var& var(Key k) const {
        auto it = vars.find(k);
        return it != vars.end() ? it->second : globalVars.at(k);
    }
    std::string nameOf(Key k) const { return "'" + var(k).name + "'"; }
    // The variable a location belongs to: 's' for 's.pos.x'.
    std::string ownerOf(Key k) const {
        const std::string& n = var(k).name;
        return "'" + n.substr(0, std::min(n.find('.'), n.find('['))) + "'";
    }

    // Registers the locations of a variable (or parameter pointee) of type t at key k: one,
    // or one per scalar field if it holds structs.
    static void declare(std::map<Key, Var>& m, Key k, const TypeP& t, const std::string& name) {
        if (!hasStruct(t)) {
            m[k] = {t, name};
            return;
        }
        for (const Leaf& l : leaves(t)) {
            TypeP lt = l.type;
            if (l.inArray) lt = makeType(Type::Array, 0, l.type), lt->count = l.count; // joined over the elements
            std::string n = name[0] == '*' && l.path[0] == '.' ? name.substr(1) + "->" + l.path.substr(1) : name + l.path;
            m[k + (Key)l.off] = {lt, n};
        }
    }

    // The locations a pointer to `pointee` covers when it targets t: t itself, or every field.
    static std::vector<std::pair<Key, TypeP>> cover(Key t, const TypeP& pointee) {
        if (pointee->kind != Type::Struct) return {{t, pointee}};
        std::vector<std::pair<Key, TypeP>> r;
        for (const Leaf& l : leaves(pointee)) r.push_back({t + (Key)l.off, l.type});
        return r;
    }
    static std::set<Key> coverKeys(const PtrSet& p, const TypeP& pointee) {
        std::set<Key> r;
        for (Key t : p.targets)
            for (auto& c : cover(t, pointee)) r.insert(c.first);
        return r;
    }
    // The field at `off` of whatever p points to.
    static PtrSet shift(PtrSet p, uint64_t off) {
        std::set<Key> t;
        for (Key k : p.targets) t.insert(k + (Key)off);
        p.targets = t;
        return p;
    }
    bool isArray(Key k) const { return var(k).type->kind == Type::Array; }
    // The type of what is stored at k: for an array, its element (all elements share one value).
    const TypeP& cell(Key k) const { return isArray(k) ? var(k).type->base : var(k).type; }

    // Can't change behind our back: const, a frozen pointee, or frozen by a stored pointer.
    bool stable(const State& s, Key k) const { return !cell(k)->mut || s.frozen.count(k); }
    // May be changed by code we can't see (callees, other pointers).
    bool exposed(const State& s, Key k) const {
        return (isGlobal(k) || isParam(k) || s.escaped.count(k)) && !stable(s, k);
    }

    // The range a location can never leave.
    Bound invariant(const State& s, Key k) const {
        auto it = s.pins.find(k);
        if (it != s.pins.end()) return it->second;
        const TypeP& t = cell(k);
        if (t->kind != Type::Int) return Bound{};
        return isParam(k) ? viewOf(t) : rangeOf(t);
    }

    Val get(const State& s, Key k) const {
        auto it = s.vars.find(k);
        if (it != s.vars.end()) return it->second;
        Val v;
        if (cell(k)->kind == Type::Int) v.b = invariant(s, k);
        else v.p.unknown = true;
        return v;
    }

    static Key keyOf(const Expr* e) { return e->kind == EK::Local ? localKey(e->value) : globalKey(e->value); }

    static bool sameShape(const TypeP& a, const TypeP& b) {
        return (a->kind == Type::Int && b->kind == Type::Int && a->size == b->size) ||
               (a->kind == Type::Ptr && b->kind == Type::Ptr);
    }

    static Bound wrap(const Bound& b, int size) { return b.hi <= maxOf(size) ? b : Bound::full(size); }
    static uint64_t mask(uint64_t v, int size) { return v & maxOf(size); }
    static Bound boolean() { return Bound::of(0, 1, 1); }

    void effect(Key t) {
        if (isGlobal(t)) eff.global = true;
        else if (isParam(t)) eff.params.insert(slotOf(t));
    }
    // Reading t: published if t can change between calls.
    void read(const State& s, Key t) {
        if (stable(s, t)) return;
        if (isGlobal(t)) eff.readGlobals.insert((uint64_t)(t - GLOBAL));
        else if (isParam(t)) eff.readParams.insert(slotOf(t));
    }

    // Forget facts about array k or whose index uses k (k's value may have changed).
    static void invalidate(State& s, Key k) {
        for (auto it = s.facts.begin(); it != s.facts.end();)
            if (it->first.first == k || it->second.deps.count(k)) it = s.facts.erase(it);
            else ++it;
    }
    template <class Pred> static void forgetIf(State& s, Pred p) {
        for (auto it = s.vars.begin(); it != s.vars.end();)
            if (p(it->first)) it = s.vars.erase(it);
            else ++it;
        for (auto it = s.facts.begin(); it != s.facts.end();) {
            bool gone = p(it->first.first);
            for (Key d : it->second.deps) gone |= p(d);
            if (gone) it = s.facts.erase(it);
            else ++it;
        }
    }
    // Memory reachable from outside this function may have changed: forget what we knew.
    void clobber(State& s) const {
        forgetIf(s, [&](Key k) { return exposed(s, k); });
    }
    // A write to global/param location t may also have hit any other global/param location.
    void aliasClobber(State& s, Key t) const {
        forgetIf(s, [&](Key k) { return k != t && (isGlobal(k) || isParam(k)) && !stable(s, k); });
    }

    static PtrSet unite(const PtrSet& a, const PtrSet& b) {
        PtrSet r = a;
        r.targets.insert(b.targets.begin(), b.targets.end());
        r.unknown |= b.unknown;
        return r;
    }

    static State dead() {
        State d;
        d.live = false;
        return d;
    }

    State join(const State& a, const State& b) const {
        if (!a.live) return b;
        if (!b.live) return a;
        State r;
        std::set<Key> keys;
        for (auto& kv : a.vars) keys.insert(kv.first);
        for (auto& kv : b.vars) keys.insert(kv.first);
        for (Key k : keys) {
            Val x = get(a, k), y = get(b, k);
            r.vars[k] = {::join(x.b, y.b), unite(x.p, y.p)};
        }
        r.pins = a.pins;
        for (auto& kv : b.pins) {
            auto it = r.pins.find(kv.first);
            if (it == r.pins.end() || kv.second.subsetOf(it->second)) r.pins[kv.first] = kv.second;
        }
        auto both = [](std::set<Key> x, const std::set<Key>& y) {
            x.insert(y.begin(), y.end());
            return x;
        };
        r.mutPins = both(a.mutPins, b.mutPins);
        r.escaped = both(a.escaped, b.escaped);
        r.frozen = both(a.frozen, b.frozen);
        for (auto& [k, f] : a.facts) { // only what holds on both paths
            auto it = b.facts.find(k);
            if (it != b.facts.end() && it->second.deps == f.deps)
                r.facts[k] = {::join(f.b, it->second.b), ::join(f.index, it->second.index), f.deps};
        }
        return r;
    }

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

    // What we must assume about a callee we can't see. Functions with escaping parameters
    // can't be used as function pointers, so a call through one only borrows its arguments.
    static Summary topSummary(const TypeP& ft, bool escapes = false) {
        Summary s;
        s.global = true;
        s.readUnknown = true;
        s.retOther = true;
        for (const RefSlot& r : refSlots(ft)) {
            if (r.pointee->comut) s.params.insert(r.id);
            if (escapes) s.escapes[r.id].global = true;
        }
        return s;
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
            Bound cur = get(s, paramKey(slotId(i, 0))).b, out = exitOf(pt->base);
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

    // ----- escapes -----

    // Pointer value v is stored somewhere that outlives this call (`Global`), into the
    // pointee of parameter `into`, or returned. Pointers to our parameters' pointees are
    // published; pointers to our own locals would dangle.
    enum class Dest { Global, Into, Return }; // Into: the pointee of RefSlot `into`
    void escape(const PtrSet& v, Dest d, size_t into, int line) {
        for (Key k : v.targets) {
            if (isParam(k)) {
                Escape& e = eff.escapes[slotOf(k)];
                if (d == Dest::Global) e.global = true;
                else if (d == Dest::Into) e.into.insert(into);
                else e.ret = true;
            } else if (isLocal(k)) {
                std::string where = d == Dest::Return ? " is returned"
                                  : d == Dest::Global ? " escapes into a global"
                                                      : " escapes into " + slotLabel(*fn, into);
                err(line, "a pointer to local " + ownerOf(k) + where + "; it would outlive the variable");
            }
        }
    }
    // v is stored into each location of `dest`.
    void escapeInto(const State& s, const PtrSet& v, const PtrSet& dest, int line) {
        if (v.targets.empty()) return;
        if (dest.unknown) escape(v, Dest::Global, 0, line);
        for (Key t : dest.targets) {
            if (isParam(t)) escape(v, Dest::Into, slotOf(t), line);
            else if (isGlobal(t) || s.escaped.count(t)) escape(v, Dest::Global, 0, line);
        }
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

    // ----- pointer views -----

    // Without knowing the target, a pointer conversion is only safe if the views agree.
    void staticViewCheck(const TypeP& sp, const TypeP& dp, int line) {
        std::string what = "cannot convert a " + typeStr(sp) + "* of unknown target into a " + typeStr(dp) + "*";
        if (dp->kind == Type::Int) {
            if (sp->kind == Type::Int && sp->size == dp->size) {
                Bound vs = viewOf(sp);
                if (!vs.subsetOf(rangeOf(dp)) || (dp->comut && !viewOf(dp).subsetOf(vs))) err(line, what);
            } else if (dp->bounded) {
                err(line, what);
            }
        } else if (dp->comut && sp->kind == Type::Int && sp->bounded) {
            err(line, what);
        }
    }

    // A frozen pointer to t: nothing may write t while it exists.
    void freeze(Key t, Mode m, int line, State& s) {
        std::string who = nameOf(t);
        if (isParam(t)) err(line, "cannot freeze " + who + ": the caller may still change it");
        else if (s.mutPins.count(t))
            err(line, "cannot freeze " + who + ": a writable pointer to it was stored, and may still write it");
        else if (m == Mode::Store) {
            if (isGlobal(t)) err(line, "cannot keep a frozen pointer to mutable global " + who + "; any function may write it");
            else s.frozen.insert(t);
        }
    }

    // Converting a pointer to location t into a pointer to dp.
    void targetCheck(Key t, const TypeP& dp, Mode m, int line, State& s) {
        const TypeP& tt = cell(t);
        std::string who = nameOf(t);
        if (!dp->mut && !stable(s, t)) freeze(t, m, line, s);
        if (dp->comut && s.frozen.count(t))
            err(line, who + " is frozen by a stored 'T*' pointer; it can't be written any more");
        bool boundedTarget = tt->kind == Type::Int && invariant(s, t) != Bound::full(tt->size);
        if (dp->kind != Type::Int || tt->kind != Type::Int || tt->size != dp->size) {
            if (dp->kind == Type::Int && dp->bounded)
                err(line, "cannot view " + who + " (" + typeStr(tt) + ") through a " + typeStr(dp) + "*");
            else if (dp->comut && boundedTarget)
                err(line, who + " is bounded; it cannot be written through a " + typeStr(dp) + "*");
            if (m == Mode::Store) s.escaped.insert(t);
            return;
        }
        Bound inv = invariant(s, t), cur = get(s, t).b, entry = rangeOf(dp), view = viewOf(dp);
        if (dp->comut && !view.subsetOf(inv))
            err(line, "a " + typeStr(dp) + "* could write values outside " + who + "'s range " + rangeStr(inv) +
                          "; a pointer's range must be within the range of everything it points to");
        if (!cur.subsetOf(entry))
            err(line, who + " may be " + rangeStr(cur) + ", outside the pointer's range " + rangeStr(entry) +
                          "; check it with 'in' first");
        if (m != Mode::Store) return;
        s.escaped.insert(t);
        if (dp->comut) { // every later write must fit what this pointer will read
            auto pin = s.pins.find(t);
            if (s.mutPins.count(t) && pin != s.pins.end() && pin->second != view)
                err(line, who + " is already pointed to as " + rangeStr(pin->second) +
                              "; all writable pointers to it must use the same range");
            else if (isGlobal(t) && view != inv)
                err(line, "a writable pointer to global " + who + " must use its declared range " + rangeStr(inv));
            else s.pins[t] = view, s.mutPins.insert(t);
        } else if (dp->mut && !inv.subsetOf(entry)) { // reads through this view assume `entry` from now on
            if (s.mutPins.count(t) || isGlobal(t))
                err(line, who + " may later hold values outside " + rangeStr(entry));
            else s.pins[t] = *meet(inv, entry); // non-empty: it contains cur
        }
    }

    // Every location a pointer to sp viewed as a pointer to dp covers, for each target.
    void targetChecks(const PtrSet& p, const TypeP& sp, const TypeP& dp, Mode m, int line, State& s) {
        for (Key t : p.targets) {
            if (dp->kind == Type::Struct) // same struct: each field is viewed with dp's qualifiers
                for (auto& [k, lt] : cover(t, dp)) targetCheck(k, lt, m, line, s);
            else if (sp->kind == Type::Struct) // a void* to a struct
                for (auto& c : cover(t, sp)) targetCheck(c.first, dp, m, line, s);
            else targetCheck(t, dp, m, line, s);
        }
    }

    void pointerConvert(const PtrSet& p, const TypeP& from, const TypeP& to, Mode m, int line, State& s) {
        const TypeP &dp = to->base, &sp = from->base;
        if (dp->kind == Type::Func || sp->kind == Type::Func) return; // signatures are matched exactly
        if (p.unknown) staticViewCheck(sp, dp, line);
        targetChecks(p, sp, dp, m, line, s);
    }

    // Can a pointer to sp keep its targets as a pointer to dp? (Everything else is .dmmr-only.)
    static bool compatible(const TypeP& sp, const TypeP& dp) {
        return dp->kind == Type::Void || sameType(sp, dp, false, false) ||
               (sp->kind == Type::Struct && dp->kind == Type::Struct && sp->def->derivesFrom(dp->def.get()));
    }

    // A value of type `from` used where `to` is expected.
    Val convert(Val v, const TypeP& from, const TypeP& to, Mode m, int line, State& s, const std::string& what) {
        if (to->kind == Type::Int) {
            Bound b = from->kind == Type::Int ? v.b : Bound::full(8);
            Val r;
            if (to->bounded) {
                Bound view = viewOf(to);
                if (!b.subsetOf(view)) {
                    err(line, what + ": value may be " + rangeStr(b) + ", outside " + intName(to->size) + ":" +
                                  rangeStr(view) + "; check it with 'in' first");
                    b = view;
                }
                r.b = b;
            } else {
                r.b = wrap(b, to->size);
            }
            return r;
        }
        if (to->kind == Type::Ptr && (from->kind != Type::Ptr || !compatible(from->base, to->base))) {
            // Only in a .dmmr file: an int or an unrelated pointer becomes a pointer we know
            // nothing about (a literal 0 stays null).
            if (from->kind == Type::Ptr || !v.b.isSingle() || v.b.lo != 0) v.p = PtrSet{{}, true};
            return v;
        }
        if (to->kind == Type::Ptr && from->kind == Type::Ptr) pointerConvert(v.p, from, to, m, line, s);
        if (to->kind == Type::Array) // an array argument: the parameter is a view of every element
            targetChecks(v.p, from->base, to->base, m, line, s);
        return v;
    }

    // ----- memory -----

    Val load(const PtrSet& p, const TypeP& t, const State& s) {
        Val r;
        bool known = !p.unknown && !p.targets.empty();
        if (p.unknown) eff.readUnknown = true;
        for (Key k : p.targets) read(s, k);
        if (t->kind == Type::Ptr) {
            r.p.unknown = !known;
            if (known)
                for (Key k : p.targets) {
                    if (sameShape(cell(k), t)) r.p = unite(r.p, get(s, k).p);
                    else r.p.unknown = true;
                }
            return r;
        }
        if (t->kind != Type::Int) return r;
        if (!known) {
            r.b = viewOf(t);
            return r;
        }
        bool first = true;
        for (Key k : p.targets) {
            Bound b = sameShape(cell(k), t) ? get(s, k).b : Bound::full(t->size);
            r.b = first ? b : ::join(r.b, b);
            first = false;
        }
        return r;
    }

    // *p = v
    Val store(const PtrSet& p, const TypeP& pointee, Val v, const TypeP& from, State& s, int line,
              const std::string& what = "store through pointer") {
        v = convert(v, from, pointee, Mode::Store, line, s, what);
        bool strong = p.targets.size() == 1 && !p.unknown && !isArray(*p.targets.begin());
        if (pointee->kind == Type::Ptr) escapeInto(s, v.p, p, line);
        for (Key t : p.targets) {
            const TypeP& tt = cell(t);
            if (s.frozen.count(t)) err(line, nameOf(t) + " is frozen by a stored 'T*' pointer; it can't be written any more");
            invalidate(s, t);
            if (!sameShape(tt, pointee)) {
                s.vars.erase(t); // some of its bytes changed: back to its invariant
            } else if (tt->kind == Type::Int) {
                Bound inv = invariant(s, t);
                if (!v.b.subsetOf(inv))
                    err(line, "store may put " + rangeStr(v.b) + " into " + nameOf(t) + ", whose range is " + rangeStr(inv));
                s.vars[t] = {strong ? v.b : ::join(get(s, t).b, v.b), {}};
            } else {
                s.vars[t] = {{}, strong ? v.p : unite(get(s, t).p, v.p)};
            }
            effect(t);
            if (isGlobal(t) || isParam(t)) aliasClobber(s, t);
        }
        if (p.unknown) {
            eff.global = true;
            clobber(s);
        }
        return v;
    }

    // a[i] = v, where arr is what a refers to: a store, except that facts about elements
    // that can't be a[i] survive, and a[i] itself is known to be v until something changes.
    Val storeElement(const Expr* l, const PtrSet& arr, Val v, const TypeP& from, State& s, int line) {
        Bound idx = indexRange(l, s);
        auto fk = factKey(l, arr);
        std::map<FactKey, Fact> keep;
        if (fk)
            for (auto& [k, f] : s.facts)
                if (k.first == fk->first.first && !meet(f.index, idx) && !f.deps.count(k.first)) keep[k] = f;
        v = store(arr, l->type, v, from, s, line,
                  l->kind == EK::Index ? "assignment to an element of '" + l->a->name + "'" : "assignment to '" + l->name + "'");
        for (auto& kv : keep) s.facts.insert(kv);
        if (fk && l->type->kind == Type::Int) s.facts[fk->first] = {v.b, idx, fk->second};
        return v;
    }

    // x = v
    Val writeVar(Key k, const Expr* lhs, Val v, const TypeP& from, State& s, int line) {
        v = convert(v, from, lhs->type, Mode::Store, line, s, "assignment to '" + lhs->name + "'");
        if (s.frozen.count(k))
            err(line, "'" + lhs->name + "' is frozen by a stored 'T*' pointer to it; it can't change any more");
        if (lhs->type->kind == Type::Int) {
            auto pin = s.pins.find(k);
            if (pin != s.pins.end() && !v.b.subsetOf(pin->second)) {
                err(line, "'" + lhs->name + "' is pointed to with range " + rangeStr(pin->second) + "; value may be " +
                              rangeStr(v.b));
                v.b = pin->second;
            }
        }
        if (lhs->type->kind == Type::Ptr && (isGlobal(k) || s.escaped.count(k))) escape(v.p, Dest::Global, 0, line);
        if (isGlobal(k)) {
            effect(k);
            aliasClobber(s, k);
        }
        invalidate(s, k);
        s.vars[k] = v;
        return v;
    }

    // ----- expressions -----

    Val eval(const Expr* e, State& s) {
        Val r;
        switch (e->kind) {
        case EK::Num: r.b = Bound::single(e->value); return r;
        case EK::Func:
            if (!sums[e->value].escapes.empty())
                err(e->line, "'" + e->name + "' lets a pointer parameter escape, so it can't be used as a function pointer");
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
                    store(shift(dst, f.off), f.type, v, f.type, s, e->line, "copy into '" + l->name + f.path + "'");
                }
                r.p = dst;
                return r;
            }
            if (!indexes(l).empty()) { // same order as the interpreter: element address, then value
                PtrSet arr = addressOf(l, s);
                Val v = eval(e->b.get(), s);
                return storeElement(l, arr, v, e->b->type, s, e->line);
            }
            if (l->kind == EK::Deref || l->kind == EK::Member) {
                PtrSet p = addressOf(l, s);
                Val v = eval(e->b.get(), s);
                return store(p, l->type, v, e->b->type, s, e->line,
                             l->kind == EK::Member ? "assignment to '" + l->name + "'" : "store through pointer");
            }
            Val v = eval(e->b.get(), s);
            return writeVar(keyOf(l), l, v, e->b->type, s, e->line);
        }
        case EK::Call: return call(e, s);
        }
        return r;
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
        Summary sum = idx >= 0 ? sums[idx] : topSummary(ft);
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
                args[i] = convert(args[i], e->args[i]->type, pt, mode(slotId(i, 0)), e->line, s, what);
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

        // A writable pointer argument must not alias another pointer argument.
        for (auto i = slots.begin(); i != slots.end(); ++i)
            for (auto j = std::next(i); j != slots.end(); ++j) {
                const Arg &a = i->second, &b = j->second;
                if (!a.r.pointee->comut && !b.r.pointee->comut) continue;
                std::set<Key> kb = coverKeys(b.p, b.r.pointee);
                bool plain = a.r.path.empty() && b.r.path.empty();
                for (Key k : coverKeys(a.p, a.r.pointee))
                    if (kb.count(k))
                        err(e->line, (plain ? "arguments " + std::to_string(a.r.param + 1) + " and " + std::to_string(b.r.param + 1)
                                            : a.label + " and " + b.label) +
                                         " of " + fname + " may both point to " + nameOf(k) +
                                         "; a writable pointer argument must not alias another argument");
            }
        // A mutable global frozen for the call must not be written by the callee itself.
        if (sum.global)
            for (auto& [id, a] : slots) {
                if (a.r.pointee->mut) continue;
                for (Key k : coverKeys(a.p, a.r.pointee))
                    if (isGlobal(k) && !stable(s, k))
                        err(e->line, a.label + " of " + fname + " freezes mutable global " + nameOf(k) + ", but " + fname +
                                         " may write globals");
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
        if (sum.effectless() || (!sum.conds.empty() && satisfied(sum.conds, args, ft, s))) site.global = false, site.params.clear();
        if (site.global) {
            eff.global = true;
            clobber(s);
        }
        for (size_t j : site.params) {
            const Arg& a = slots.at(j);
            const PtrSet& p = a.p;
            bool strong = !a.r.inArray && p.targets.size() == 1 && !p.unknown && !isArray(*p.targets.begin());
            for (Key target : p.targets)
                for (auto& [t, lt] : cover(target, a.r.pointee)) {
                    if (!lt->comut) continue; // a field that isn't 'mut' can't have changed
                    effect(t);
                    invalidate(s, t);
                    if (lt->kind == Type::Int && sameShape(cell(t), lt)) {
                        Bound out = exitOf(lt); // what the callee guarantees on return
                        s.vars[t] = {strong && !isArray(t) ? out : ::join(get(s, t).b, out), {}};
                    } else {
                        s.vars.erase(t); // state unknown: back to its declared (or pinned) range
                    }
                    if (isGlobal(t) || isParam(t)) aliasClobber(s, t);
                }
            if (p.unknown) {
                eff.global = true;
                clobber(s);
            }
        }
        if (ret->kind == Type::Int) r.b = rangeOf(ret);
        return r;
    }
};
