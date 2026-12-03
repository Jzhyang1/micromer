#pragma once
// Locations, values and the rules for moving a value into one, shared by the analyzer.
//
// A location is a scalar a pointer can name: a local, a global, a parameter's pointee, or one
// field of any of those (keyed by the variable's key plus the field's offset). The rules are
// the typing and pinning half of the analysis: whether a value of one type may be used as
// another (`convert`: bounds, pointer views, struct fields, array arguments), what doing so
// does to the target (`targetCheck`: loans that pin or freeze it), and what a write does
// (`assign`/`write`: loan checks, strong or weak updates, effects, escapes).
//
// A pointee is frozen (`T*`), a read-only view of changing data (`T mut*`), or a writable
// view (`T comut*`). A pointer's pointee range must be at least as restrictive as every
// variable it may point to, and the variable's current value must already be inside it.
// Storing a pointer records a *loan* on the variable. A writable or narrowing read-only loan
// pins it: every later write must fit the pointer's range. A frozen loan needs no writable
// loans, and the variable can't be written again (for the rest of its life if the pointer is
// stored, or for the duration of a call it's borrowed by).
#include <algorithm>
#include <map>
#include "ast.h"

class TAnalyzer {
public:
    // Human-readable published summary of one function.
    static std::string describe(const Program& prog, const Function& f) {
        std::string out = f.name + "(";
        for (size_t i = 0; i < f.type->params.size(); i++)
            out += (i ? ", " : "") + typeStr(f.type->params[i]) + (f.paramNames[i].empty() ? "" : " " + f.paramNames[i]);
        out += ")";
        for (size_t i = 0; i < f.type->ensures.size(); i++)
            out += (i ? " && " : " ensures ") + condStr(f.type->ensures[i], f.paramNames[f.type->ensures[i].param]);
        auto param = [&](size_t slot) { return slotLabel(f.type, slot); };
        auto gname = [&](uint64_t a) {
            for (auto& g : prog.globals) if (g->addr == a) return g->name;
            return std::string("?");
        };
        if (const auto& d = f.type->effects) { // as written: `effects (...)`
            std::vector<std::string> items;
            for (size_t p : d->params) items.push_back(param(p) + " written");
            for (uint64_t a : d->writeGlobals) items.push_back(gname(a) + " written");
            if (d->writeUnknown) items.push_back("unknown written");
            for (size_t p : d->readParams) items.push_back(param(p) + " read");
            for (uint64_t a : d->readGlobals) items.push_back(gname(a) + " read");
            if (d->readUnknown) items.push_back("unknown read");
            for (auto& [p, e] : d->escapes) {
                std::string n = slotLabel(f.type, p, false);
                if (e.global) items.push_back(n + " escapes");
                if (e.ret) items.push_back(n + " returned");
                for (size_t q : e.into) items.push_back(n + " escapes into " + param(q));
            }
            out += " effects (";
            for (size_t i = 0; i < items.size(); i++) out += (i ? ", " : "") + items[i];
            out += ")";
        }
        out += " -> " + typeStr(f.type->base) + ": ";
        const Summary& s = f.summary;
        auto list = [](const std::vector<std::string>& xs) {
            std::string r;
            for (auto& x : xs) r += (r.empty() ? "" : ", ") + x;
            return r;
        };
        std::vector<std::string> writes, reads, parts;
        for (uint64_t a : s.writeGlobals) writes.push_back(gname(a));
        if (s.writeUnknown) writes.push_back("unknown memory");
        for (size_t p : s.params) writes.push_back(param(p));
        for (uint64_t a : s.readGlobals) reads.push_back(gname(a));
        for (size_t p : s.readParams) reads.push_back(param(p));
        if (s.readUnknown) reads.push_back("unknown memory");

        if (s.stateless()) parts.push_back("stateless");
        else if (s.effectless()) parts.push_back("effectless");
        else if (s.conds.empty()) parts.push_back("effectful, writes " + list(writes));
        else {
            std::string c = "effectless if ";
            for (size_t i = 0; i < s.conds.size(); i++) {
                const Cond& cd = s.conds[i];
                c += (i ? " && " : "") + std::string(cd.deref ? "*" : "") + f.paramNames[cd.param] + " in " + rangeStr(cd.range);
            }
            parts.push_back(c + ", otherwise writes " + list(writes));
        }
        if (!reads.empty()) parts.push_back("reads " + list(reads));
        for (auto& [p, e] : s.escapes) {
            std::vector<std::string> to;
            if (e.global) to.push_back("global");
            for (size_t q : e.into) to.push_back(param(q));
            if (e.ret) to.push_back("return");
            parts.push_back(slotLabel(f.type, p, false) + " escapes to " + list(to));
        }
        std::string r;
        for (auto& p : parts) r += (r.empty() ? "" : "; ") + p;
        return out + r;
    }

protected:
    // What we must assume about a callee we can't see. Functions with escaping parameters
    // can't be used as function pointers, so a call through one only borrows its arguments.
    static Summary topSummary(const TypeP& ft, bool escapes = false) {
        Summary s;
        s.writeUnknown = true;
        s.readUnknown = true;
        s.retOther = true;
        for (const RefSlot& r : refSlots(ft)) {
            if (r.pointee->comut) s.params.insert(r.id);
            if (escapes) s.escapes[r.id].global = true;
        }
        return s;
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
        int fn = -1; // a function named directly, until it is converted to a function pointer
        bool operator==(const Val& o) const { return b == o.b && p == o.p; }
    };
    struct Fact { // a[e] is in `b`, while nothing in `deps` (or a) changes
        Bound b;
        Bound index; // the values e may have
        std::set<Key> deps;
        bool operator==(const Fact& o) const { return b == o.b && index == o.index && deps == o.deps; }
    };
    using FactKey = std::pair<Key, std::string>; // array location, canonical index expression
    // A stored pointer to a location, as in Rust's borrow checker but without lifetimes: it
    // lasts as long as the location. Borrows for the duration of a call aren't recorded.
    struct Loan {
        enum Kind { Freeze, View, Write } kind; // T*: no more writes; T mut* / T comut*: writes must stay in `range`
        std::optional<Bound> range;
        bool operator==(const Loan& o) const { return kind == o.kind && range == o.range; }
    };
    struct State {
        bool live = true;              // false: unreachable
        std::map<Key, Val> vars;       // absent: anything its invariant allows
        std::map<Key, std::vector<Loan>> loans; // present, even if empty: its address is stored somewhere
        std::map<FactKey, Fact> facts;
        bool operator==(const State& o) const {
            return live == o.live && vars == o.vars && loans == o.loans && facts == o.facts;
        }
    };
    // How a pointer is being converted: Borrow is for the duration of a call; Store keeps the
    // pointer around.
    enum class Mode { Store, Borrow };

    std::map<Key, Var> globalVars, vars; // vars: the current function's locals and params
    std::vector<Summary> sums;           // of every function, by index
    std::map<Key, Key> globalOwner;      // each location of a global: the global's own key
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

    // ----- loans -----

    static bool escaped(const State& s, Key k) { return s.loans.count(k); }
    static bool lent(const State& s, Key k, Loan::Kind kind) {
        auto it = s.loans.find(k);
        return it != s.loans.end() &&
               std::any_of(it->second.begin(), it->second.end(), [&](const Loan& l) { return l.kind == kind; });
    }
    // The range a stored writable pointer to k assumes (all of them agree), if there is one.
    static std::optional<Bound> writer(const State& s, Key k) {
        auto it = s.loans.find(k);
        if (it != s.loans.end())
            for (const Loan& l : it->second)
                if (l.kind == Loan::Write) return l.range;
        return std::nullopt;
    }
    static bool pinned(const State& s, Key k) {
        auto it = s.loans.find(k);
        return it != s.loans.end() &&
               std::any_of(it->second.begin(), it->second.end(), [](const Loan& l) { return l.range.has_value(); });
    }
    static void lend(State& s, Key k, const Loan& l) {
        auto& ls = s.loans[k];
        if (std::find(ls.begin(), ls.end(), l) == ls.end()) ls.push_back(l);
    }

    // Can't change behind our back: const, a frozen pointee, or frozen by a stored pointer.
    bool stable(const State& s, Key k) const { return !cell(k)->mut || lent(s, k, Loan::Freeze); }
    // May be changed by code we can't see (callees, other pointers).
    bool exposed(const State& s, Key k) const {
        return (isGlobal(k) || isParam(k) || escaped(s, k)) && !stable(s, k);
    }

    // The range a location can never leave: its declared range, narrowed by every stored
    // pointer's. Loans joined from two branches may have disjoint ranges; then the later
    // one is ignored rather than reported.
    Bound invariant(const State& s, Key k) const {
        const TypeP& t = cell(k);
        if (t->kind != Type::Int) return Bound{};
        Bound r = rangeOf(t);
        if (auto i = pointeeOf(k)) r = viewOf(fn->type, *i); // it may also hold its exit range
        auto it = s.loans.find(k);
        if (it != s.loans.end())
            for (const Loan& l : it->second)
                if (l.range)
                    if (auto m = meet(r, *l.range)) r = *m;
        return r;
    }

    // The pointer parameter whose own int pointee is k (`*p`; not a field of it, nor what a
    // pointer field of a struct parameter points to). Only these can have an exit range.
    std::optional<size_t> pointeeOf(Key k) const {
        if (!isParam(k)) return std::nullopt;
        size_t slot = slotOf(k), i = slotParam(slot);
        const TypeP& pt = fn->type->params[i];
        if (k != paramKey(slot) || slot != slotId(i, 0) || pt->kind != Type::Ptr || pt->base->kind != Type::Int)
            return std::nullopt;
        return i;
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

    // Summaries name a global by the address of the whole variable, not of the field written.
    uint64_t globalAddr(Key t) const { return (uint64_t)(globalOwner.at(t) - GLOBAL); }
    std::string globalName(uint64_t addr) const { return ownerOf(globalKey(addr)); }

    void effect(Key t) {
        if (isGlobal(t)) eff.writeGlobals.insert(globalAddr(t));
        else if (isParam(t)) eff.params.insert(slotOf(t));
    }
    // Reading t: published if t can change between calls.
    void read(const State& s, Key t) {
        if (stable(s, t)) return;
        if (isGlobal(t)) eff.readGlobals.insert(globalAddr(t));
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
    // A write to global/param location t may also have hit another global, or a parameter's
    // pointee if t is a global (`&g` may have been passed in). Parameter pointees can't hit each
    // other: every call checks that a writable argument aliases no other argument.
    void aliasClobber(State& s, Key t) const {
        forgetIf(s, [&](Key k) { return k != t && (isGlobal(k) || (isParam(k) && !isParam(t))) && !stable(s, k); });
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
        r.loans = a.loans; // a pointer stored on either path may exist
        for (auto& [k, ls] : b.loans) {
            r.loans[k];
            for (const Loan& l : ls) lend(r, k, l);
        }
        for (auto& [k, f] : a.facts) { // only what holds on both paths
            auto it = b.facts.find(k);
            if (it != b.facts.end() && it->second.deps == f.deps)
                r.facts[k] = {::join(f.b, it->second.b), ::join(f.index, it->second.index), f.deps};
        }
        return r;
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
                                                      : " escapes into " + slotLabel(fn->type, into);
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
            else if (isGlobal(t) || escaped(s, t)) escape(v, Dest::Global, 0, line);
        }
    }

    // ----- pointer views -----

    // Without knowing the target, a pointer conversion is only safe if the views agree.
    // `view`: what a callee may write through dp, if its contract widens dp's range.
    void staticViewCheck(const TypeP& sp, const TypeP& dp, const Bound* view, int line) {
        if (dp->kind != Type::Int) return; // sp is the same type, up to qualifiers and ranges
        Bound vs = rangeOf(sp);
        if (!vs.subsetOf(rangeOf(dp)) || (dp->comut && !(view ? *view : rangeOf(dp)).subsetOf(vs)))
            err(line, "cannot convert a " + typeStr(sp) + "* of unknown target into a " + typeStr(dp) + "*");
    }

    // A frozen pointer to t: nothing may write t while it exists.
    void freeze(Key t, Mode m, int line, State& s) {
        std::string who = nameOf(t);
        if (isParam(t)) err(line, "cannot freeze " + who + ": the caller may still change it");
        else if (lent(s, t, Loan::Write))
            err(line, "cannot freeze " + who + ": a writable pointer to it was stored, and may still write it");
        else if (m == Mode::Store) {
            if (isGlobal(t)) err(line, "cannot keep a frozen pointer to mutable global " + who + "; any function may write it");
            else lend(s, t, {Loan::Freeze, std::nullopt});
        }
    }

    // Converting a pointer to location t into a pointer to dp.
    void targetCheck(Key t, const TypeP& dp, Mode m, int line, State& s, const Bound* writes = nullptr) {
        const TypeP& tt = cell(t);
        std::string who = nameOf(t);
        if (!dp->mut && !stable(s, t)) freeze(t, m, line, s);
        if (dp->comut && lent(s, t, Loan::Freeze))
            err(line, who + " is frozen by a stored 'T*' pointer; it can't be written any more");
        if (m == Mode::Store) s.loans[t]; // its address is now stored, whatever else is checked below
        if (dp->kind != Type::Int || tt->kind != Type::Int) return; // a pointer: nothing to pin
        Bound inv = invariant(s, t), cur = get(s, t).b, entry = rangeOf(dp), view = writes ? *writes : entry;
        if (dp->comut && !view.subsetOf(inv))
            err(line, "a " + typeStr(dp) + "* " + (writes ? "(" + rangeStr(view) + " with the callee's exit range) " : "") +
                          "could write values outside " + who + "'s range " + rangeStr(inv) +
                          "; a pointer's range must be within the range of everything it points to");
        if (!cur.subsetOf(entry))
            err(line, who + " may be " + rangeStr(cur) + ", outside the pointer's range " + rangeStr(entry) +
                          "; check it with 'in' first");
        if (m != Mode::Store) return;
        if (dp->comut) { // every later write must fit what this pointer will read
            auto w = writer(s, t);
            if (w && *w != view)
                err(line, who + " is already pointed to as " + rangeStr(*w) +
                              "; all writable pointers to it must use the same range");
            else if (isGlobal(t) && view != inv)
                err(line, "a writable pointer to global " + who + " must use its declared range " + rangeStr(inv));
            else lend(s, t, {Loan::Write, view});
        } else if (dp->mut && !inv.subsetOf(entry)) { // reads through this view assume `entry` from now on
            if (writer(s, t) || isGlobal(t))
                err(line, who + " may later hold values outside " + rangeStr(entry));
            else lend(s, t, {Loan::View, entry}); // invariant() meets it with the rest; non-empty, as it contains cur
        }
    }

    // Every location a pointer to sp viewed as a pointer to dp covers, for each target.
    void targetChecks(const PtrSet& p, const TypeP& dp, Mode m, int line, State& s, const Bound* view = nullptr) {
        for (Key t : p.targets)
            for (auto& [k, lt] : cover(t, dp)) targetCheck(k, lt, m, line, s, view); // a struct: each field with dp's qualifiers
    }

    void pointerConvert(const PtrSet& p, const TypeP& from, const TypeP& to, Mode m, int line, State& s, const Bound* view) {
        const TypeP &dp = to->base, &sp = from->base;
        if (dp->kind == Type::Func || sp->kind == Type::Func) return; // signatures are matched exactly
        if (p.unknown) staticViewCheck(sp, dp, view, line);
        targetChecks(p, dp, m, line, s, view);
    }

    // What `sub` does that the declared effects `sup` of function type ft don't allow.
    std::vector<std::string> uncovered(const Summary& sub, const Summary& sup, const TypeP& ft) const {
        std::vector<std::string> r;
        auto q = [](const std::string& s) { return "'" + s + "'"; };
        if (!sup.writeUnknown) {
            if (sub.writeUnknown) r.push_back("may write memory of unknown reach");
            for (uint64_t a : sub.writeGlobals)
                if (!sup.writeGlobals.count(a)) r.push_back("may write " + globalName(a));
        }
        for (size_t p : sub.params)
            if (!sup.params.count(p)) r.push_back("may write " + q(slotLabel(ft, p)));
        if (!sup.readUnknown) { // reading memory of unknown reach covers every read
            if (sub.readUnknown) r.push_back("may read memory of unknown reach");
            for (uint64_t a : sub.readGlobals)
                if (!sup.readGlobals.count(a)) r.push_back("may read " + globalName(a));
            for (size_t p : sub.readParams)
                if (!sup.readParams.count(p)) r.push_back("may read " + q(slotLabel(ft, p)));
        }
        for (auto& [p, e] : sub.escapes) { // escaping to a global covers the other ways
            auto it = sup.escapes.find(p);
            Escape d = it == sup.escapes.end() ? Escape{} : it->second;
            std::string n = q(slotLabel(ft, p, false));
            if (e.global && !d.global) r.push_back("lets " + n + " escape to a global");
            if (e.ret && !d.ret && !d.global) r.push_back("may return " + n);
            for (size_t i : e.into)
                if (!d.into.count(i) && !d.global) r.push_back("may store " + n + " into " + q(slotLabel(ft, i)));
        }
        return r;
    }

    // Can a pointer to sp keep its targets as a pointer to dp? (Everything else is .dmmr-only.)
    static bool compatible(const TypeP& sp, const TypeP& dp) {
        return sameType(sp, dp, false, false) ||
               (sp->kind == Type::Struct && dp->kind == Type::Struct && sp->def->derivesFrom(dp->def.get()));
    }

    // A value of type `from` used where `to` is expected.
    // `view` widens what may be converted: for an int, the range allowed instead of to's (a
    // parameter's pointee may also take its exit range); for a pointer argument, what the
    // callee may write through it (entry and exit range).
    Val convert(Val v, const TypeP& from, const TypeP& to, Mode m, int line, State& s, const std::string& what,
                const Bound* view = nullptr) {
        if (to->kind == Type::Int) {
            Bound b = from->kind == Type::Int ? v.b : Bound::full(8);
            Val r;
            if (to->bounded) {
                Bound range = view ? *view : rangeOf(to);
                if (!b.subsetOf(range)) {
                    err(line, what + ": value may be " + rangeStr(b) + ", outside " + intName(to->size) + ":" +
                                  rangeStr(range) + "; check it with 'in' first");
                    b = range;
                }
                r.b = b;
            } else {
                r.b = wrap(b, to->size);
            }
            return r;
        }
        if (to->kind == Type::Ptr && to->base->kind == Type::Func && from->kind == Type::Ptr && from->base->kind == Type::Func) {
            // A function pointer type's effects are what calls through it assume: the function
            // must fit them. Without a list, they assume anything but escapes.
            const TypeP &ft = to->base, &src = from->base;
            Summary has = v.fn >= 0 ? sums[v.fn] : src->effects ? *src->effects : topSummary(src);
            bool named = std::any_of(src->names.begin(), src->names.end(), [](auto& n) { return !n.empty(); });
            for (const std::string& u : uncovered(has, ft->effects ? *ft->effects : topSummary(ft), named ? src : ft))
                err(line, what + ": the function " + u + ", which " +
                              (ft->effects ? "the pointer type's 'effects' don't allow" : "a pointer type without 'effects' doesn't allow"));
            v.fn = -1;
            return v;
        }
        if (to->kind == Type::Ptr && (from->kind != Type::Ptr || !compatible(from->base, to->base))) {
            // Only in a .dmmr file: an int or an unrelated pointer becomes a pointer we know
            // nothing about (a literal 0 stays null).
            if (from->kind == Type::Ptr || !v.b.isSingle() || v.b.lo != 0) v.p = PtrSet{{}, true};
            return v;
        }
        if (to->kind == Type::Ptr && from->kind == Type::Ptr) pointerConvert(v.p, from, to, m, line, s, view);
        if (to->kind == Type::Array) // an array argument: the parameter is a view of every element
            targetChecks(v.p, to->base, m, line, s);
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
            r.b = rangeOf(t);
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

    // x = v, where p is what x may be: converts v, records where a stored pointer goes, and
    // writes every target (one known target: a strong update).
    Val assign(const PtrSet& p, const TypeP& type, Val v, const TypeP& from, State& s, int line, const std::string& what) {
        std::optional<Bound> view; // writing a parameter's own pointee: its exit range is allowed too
        if (p.targets.size() == 1 && !p.unknown)
            if (auto i = pointeeOf(*p.targets.begin())) view = viewOf(fn->type, *i);
        v = convert(v, from, type, Mode::Store, line, s, what, view ? &*view : nullptr);
        if (type->kind == Type::Ptr) escapeInto(s, v.p, p, line);
        bool strong = p.targets.size() == 1 && !p.unknown;
        for (Key t : p.targets) write(s, t, type, v, strong && !isArray(t), line);
        if (p.unknown) {
            eff.writeUnknown = true;
            clobber(s);
        }
        return v;
    }

    // The one place a location changes. Unless `checked` already (a callee's exit range is
    // checked against the location when the argument is converted), v must respect t's loans.
    void write(State& s, Key t, const TypeP& type, Val v, bool strong, int line, bool checked = false) {
        const TypeP& tt = cell(t);
        if (!checked && lent(s, t, Loan::Freeze))
            err(line, nameOf(t) + " is frozen by a stored 'T*' pointer; it can't be written any more");
        invalidate(s, t);
        if (!sameShape(tt, type)) {
            s.vars.erase(t); // some of its bytes changed: back to its invariant
        } else if (tt->kind == Type::Int) {
            Bound inv = invariant(s, t);
            if (!checked && !v.b.subsetOf(inv)) {
                err(line, pinned(s, t) ? nameOf(t) + " is pointed to with range " + rangeStr(inv) + "; value may be " + rangeStr(v.b)
                                       : "store may put " + rangeStr(v.b) + " into " + nameOf(t) + ", whose range is " + rangeStr(inv));
                v.b = inv;
            }
            s.vars[t] = {strong ? v.b : ::join(get(s, t).b, v.b), {}};
        } else {
            s.vars[t] = {{}, strong ? v.p : unite(get(s, t).p, v.p)};
        }
        effect(t);
        if (isGlobal(t) || isParam(t)) aliasClobber(s, t);
    }

};
