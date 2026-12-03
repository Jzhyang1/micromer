#pragma once
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>
#include "bounds.h"
#include "source.h"

// ---------- Types ----------

struct Type;
using TypeP = std::shared_ptr<Type>;

// `x in lo:hi` on a parameter, or `*p in lo:hi` on a pointer parameter's pointee. Summaries
// publish them (conditionally effectless), and function types promise them (`ensures`).
struct Cond {
    size_t param;
    bool deref;
    Bound range;
    bool operator==(const Cond& o) const { return param == o.param && deref == o.deref && range == o.range; }
};
inline std::string condStr(const Cond& c, const std::string& param) {
    return (c.deref ? "*" : "") + param + " in " + rangeStr(c.range);
}

// Where a pointer parameter may end up after the call returns.
struct Escape {
    bool global = false;     // stored in a global (or memory of unknown reach)
    bool ret = false;        // returned
    std::set<size_t> into;   // stored into the pointee of these other parameters
    bool any() const { return global || ret || !into.empty(); }
    bool operator==(const Escape& o) const { return global == o.global && ret == o.ret && into == o.into; }
};

// Published effects of a function. It is effectless if it writes nothing outside its
// own frame; otherwise it writes globals and/or the pointees of some pointer params.
// A function type may also declare one (`effects (...)`): an upper bound on what it does.
// Pointees are named by RefSlot id (`params`, `readParams`, `escapes`, `Escape::into`), so
// a pointer field of a struct parameter has its own entry.
// When `conds` is non-empty the function is conditionally effectless: if every
// condition holds on entry it has no effects at all.
struct Summary {
    std::set<uint64_t> writeGlobals; // mutable globals it may write, by address
    bool writeUnknown = false;       // it may write any global, or memory of unknown reach (I/O)
    std::set<size_t> params;
    std::vector<Cond> conds;
    // What it reads that may change: mutable globals (by address), changing pointees of
    // pointer/array params, or memory of unknown reach. Frozen and const data don't count.
    std::set<uint64_t> readGlobals;
    std::set<size_t> readParams;
    bool readUnknown = false;
    std::map<size_t, Escape> escapes; // by parameter index; absent: borrowed only
    bool retOther = false;            // a returned pointer may point at something other than an argument
    bool writesGlobals() const { return writeUnknown || !writeGlobals.empty(); }
    bool writesGlobal(uint64_t addr) const { return writeUnknown || writeGlobals.count(addr); }
    bool effectless() const { return !writesGlobals() && params.empty(); }
    // Effectless and reads nothing that can change: same arguments, same result.
    bool stateless() const { return effectless() && readGlobals.empty() && readParams.empty() && !readUnknown; }
    bool operator!=(const Summary& o) const { return !(*this == o); }
    bool operator==(const Summary& o) const {
        return writeGlobals == o.writeGlobals && writeUnknown == o.writeUnknown && params == o.params && conds == o.conds && readGlobals == o.readGlobals &&
               readParams == o.readParams && readUnknown == o.readUnknown && escapes == o.escapes && retOther == o.retOther;
    }
};

// A struct's fields each take whole 8-byte slots (arrays inside are packed), so `size` is a
// multiple of 8. A field's own `mut` says whether it can ever change; the struct's says
// whether it can change through this variable or pointer (see fieldIn).
struct Field {
    std::string name;
    TypeP type;
    uint64_t offset;
};
struct StructDef {
    std::string name;
    std::vector<Field> fields;         // inherited ones first
    std::shared_ptr<StructDef> base;   // `extends`
    size_t inherited = 0;              // how many of `fields` come from base
    uint64_t size = 0;
    bool complete = false;
    int line = 0; // first mention
    const Field* field(const std::string& n) const {
        for (auto& f : fields) if (f.name == n) return &f;
        return nullptr;
    }
    bool derivesFrom(const StructDef* b) const {
        for (const StructDef* d = base.get(); d; d = d->base.get())
            if (d == b) return true;
        return false;
    }
};

struct Type {
    enum Kind { Void, Int, Ptr, Func, Array, Struct } kind;
    int size = 0;              // Int: width in bytes (1, 2, 4, 8)
    // Qualifiers. On a variable, `mut` means it can be assigned. On a pointee, `mut` means the
    // data may change (`T*` alone points to frozen data), and `comut` additionally lets this
    // pointer write it: `T*` frozen, `T mut*` read-only view, `T comut*` writable view.
    bool mut = false;
    bool comut = false;        // implies mut
    // Reads and writes must really happen (memory-mapped I/O). Only the C output uses it; the
    // analysis ignores it.
    bool vol = false;
    // Shared with other threads (ints and pointers only). Outside a .dmmr file only its address
    // may be taken (and it may be initialized); .dmmr code uses the atomic builtins on it.
    bool atomic = false;
    TypeP base;                // Ptr: pointee, Func: return type, Array: element
    uint64_t count = 0;        // Array: number of elements
    bool ref = false;          // Array: a parameter, held by reference (its slot stores the address)
    std::vector<TypeP> params; // Func: parameter types
    // Func: what the function guarantees on return, ordered by parameter (`ensures *n in 2:32:2`).
    // For now only `*p in lo:hi` for a `comut` pointer to an int: its pointee's exit range.
    std::vector<Cond> ensures;
    // Func: declared effects (`effects (...)`), an upper bound on its summary; absent: not declared.
    std::optional<Summary> effects;
    std::vector<std::string> names; // Func: parameter names, for messages only (may be empty)
    std::shared_ptr<StructDef> def; // Struct
    // Int only. A bounded int (`uint32_t:lo:hi:stride`) is a number confined to `range`
    // and checked statically; a plain int is a raw bit set that wraps.
    bool bounded = false;
    Bound range;
};

inline TypeP makeType(Type::Kind k, int size = 0, TypeP base = nullptr) {
    auto t = std::make_shared<Type>();
    t->kind = k;
    t->size = size;
    t->base = std::move(base);
    return t;
}

inline TypeP withMut(const TypeP& t, bool mut) {
    auto c = std::make_shared<Type>(*t);
    c->mut = mut;
    return c;
}

// Size of a value. An array used as a value is its address, so it counts as 8. A struct is
// its whole storage, so that indexing an array of structs steps over whole structs.
inline int sizeOf(const TypeP& t) {
    if (t->kind == Type::Int) return t->size;
    if (t->kind == Type::Struct) return (int)t->def->size;
    return 8;
}

// Bytes a variable of this type occupies, rounded up to whole 8-byte slots.
inline uint64_t storageOf(const TypeP& t) {
    uint64_t n = t->kind == Type::Array && !t->ref ? t->count * sizeOf(t->base) : t->kind == Type::Struct ? t->def->size : 8;
    return (n + 7) / 8 * 8;
}

// The type of field type f seen through `holder`: writable only if the field is declared
// `mut` and the holder is writable (for an array field, this applies to its elements).
inline TypeP fieldIn(const TypeP& f, const TypeP& holder) {
    auto c = std::make_shared<Type>(*f);
    if (f->kind == Type::Array) c->base = fieldIn(f->base, holder);
    else c->mut = f->mut && holder->mut, c->comut = f->mut && holder->comut, c->vol = f->vol || holder->vol;
    return c;
}

// A scalar (int or pointer) inside an aggregate. Arrays and structs are flattened: every
// scalar of the first element stands for that scalar in all elements (`count` of them).
struct Leaf {
    uint64_t off;     // byte offset in the first element
    TypeP type;       // as seen through the struct/array it is in (see fieldIn)
    bool inArray;     // part of an array: one location for many elements
    uint64_t count;   // how many elements it stands for
    std::string path; // e.g. ".pos.x" or "[].v"
};
inline void leaves(const TypeP& t, std::vector<Leaf>& out, uint64_t off = 0, bool inArray = false, uint64_t count = 1,
                   const std::string& path = "") {
    if (t->kind == Type::Struct)
        for (auto& f : t->def->fields)
            leaves(fieldIn(f.type, t), out, off + f.offset, inArray, count, path + "." + f.name);
    else if (t->kind == Type::Array) leaves(t->base, out, off, true, count * t->count, path + "[]");
    else out.push_back({off, t, inArray, count, path});
}
inline std::vector<Leaf> leaves(const TypeP& t) {
    std::vector<Leaf> r;
    leaves(t, r);
    return r;
}
inline bool hasStruct(const TypeP& t) {
    return t->kind == Type::Struct || (t->kind == Type::Array && t->base->kind == Type::Struct);
}

// Values an int of this type may hold.
inline Bound rangeOf(const TypeP& t) { return t->bounded ? t->range : Bound::full(t->size); }
// Range of the int pointee of parameter i of function type ft on return.
inline Bound exitOf(const TypeP& ft, size_t i) {
    for (const Cond& c : ft->ensures)
        if (c.deref && c.param == i) return c.range;
    return rangeOf(ft->params[i]->base);
}
// Values that may be written through parameter i's int pointee during a call: its entry and
// exit ranges.
inline Bound viewOf(const TypeP& ft, size_t i) { return join(rangeOf(ft->params[i]->base), exitOf(ft, i)); }

// Memory orderings of the atomic builtins, as in C11.
inline bool acquires(const std::string& order) { return order == "acquire" || order == "acq_rel" || order == "seq_cst"; }

inline bool sameBounds(const TypeP& a, const TypeP& b) {
    return a->bounded == b->bounded && (!a->bounded || a->range == b->range);
}

// Structural equality. Top-level mut is compared only when checkMut is set, top-level
// int ranges only when checkBounds is set; pointees are always compared exactly.
// Function signatures ignore the mut of their params/return (that's a detail of the
// function body, not the caller).
inline bool sameType(const TypeP& a, const TypeP& b, bool checkMut = true, bool checkBounds = true) {
    if (a->kind != b->kind || a->size != b->size) return false;
    if (checkMut && (a->mut != b->mut || a->comut != b->comut || a->vol != b->vol || a->atomic != b->atomic)) return false;
    if (checkBounds && a->kind == Type::Int && !sameBounds(a, b)) return false;
    if (a->kind == Type::Ptr) return sameType(a->base, b->base);
    if (a->kind == Type::Array) return a->count == b->count && sameType(a->base, b->base);
    if (a->kind == Type::Struct) return a->def == b->def;
    if (a->kind == Type::Func) {
        if (a->params.size() != b->params.size() || a->ensures != b->ensures || !sameType(a->base, b->base, false)) return false;
        for (size_t i = 0; i < a->params.size(); i++)
            if (!sameType(a->params[i], b->params[i], false)) return false;
    }
    return true;
}

inline std::string paramName(const TypeP& ft, size_t i) {
    return i < ft->names.size() && !ft->names[i].empty() ? ft->names[i] : "#" + std::to_string(i + 1);
}

inline std::string intName(int size) {
    return size == 1 ? "uint8_t" : size == 2 ? "uint16_t" : size == 4 ? "uint32_t" : "uint64_t";
}

inline std::string typeStr(const TypeP& t) {
    std::string s;
    switch (t->kind) {
    case Type::Void: s = "void"; break;
    case Type::Struct: s = "struct " + t->def->name; break;
    case Type::Int:
        s = intName(t->size);
        if (t->bounded) s += ":" + rangeStr(t->range);
        break;
    case Type::Ptr:
        return typeStr(t->base) + "*" + (t->comut ? " comut" : t->mut ? " mut" : "") + (t->vol ? " volatile" : "") + (t->atomic ? " atomic" : "");
    case Type::Array: return typeStr(t->base) + "[" + std::to_string(t->count) + "]";
    case Type::Func:
        s = typeStr(t->base) + "(";
        for (size_t i = 0; i < t->params.size(); i++) s += (i ? ", " : "") + typeStr(t->params[i]);
        s += ")";
        for (size_t i = 0; i < t->ensures.size(); i++)
            s += (i ? " && " : " ensures ") + condStr(t->ensures[i], paramName(t, t->ensures[i].param));
        return s;
    }
    s += t->comut ? " comut" : t->mut ? " mut" : "";
    return s + (t->vol ? " volatile" : "") + (t->atomic ? " atomic" : "");
}

// A pointer reachable from a parameter: the parameter itself (a pointer or an array, which
// is passed by reference), or a pointer field of a struct passed by value. Summaries name
// what it points to by its slot id.
inline size_t slotId(size_t param, uint64_t off) { return param << 24 | off; }
inline size_t slotParam(size_t slot) { return slot >> 24; }
struct RefSlot {
    size_t id, param;
    uint64_t off;     // offset of the pointer field in a struct parameter (else 0)
    TypeP ptr;        // the pointer's type, or the array parameter's
    TypeP pointee;    // what it points to (an array parameter: its element)
    bool inArray;     // one of an array of pointer fields: stands for all their pointees
    std::string path; // the field, e.g. ".next" (empty for the parameter itself)
};
inline std::vector<RefSlot> refSlots(const TypeP& ft) {
    std::vector<RefSlot> r;
    for (size_t i = 0; i < ft->params.size(); i++) {
        const TypeP& pt = ft->params[i];
        if (pt->kind == Type::Array || (pt->kind == Type::Ptr && pt->base->kind != Type::Func))
            r.push_back({slotId(i, 0), i, 0, pt, pt->base, false, ""});
        else if (pt->kind == Type::Struct)
            for (const Leaf& l : leaves(pt))
                if (l.type->kind == Type::Ptr && l.type->base->kind != Type::Func)
                    r.push_back({slotId(i, l.off), i, l.off, l.type, l.type->base, l.inArray, l.path});
    }
    return r;
}
// How a summary names RefSlot `slot` of function type ft: what it points to (`*p`, `a[]`,
// `*s.next`), or the pointer itself (`p`, `s.next`).
inline std::string slotLabel(const TypeP& ft, size_t slot, bool pointee = true) {
    for (const RefSlot& r : refSlots(ft)) {
        if (r.id != slot) continue;
        std::string n = paramName(ft, r.param) + r.path;
        if (r.ptr->kind == Type::Array) return pointee ? n + "[]" : n;
        return pointee ? "*" + n : n;
    }
    return "?";
}

// ---------- Expressions ----------

enum class EK { Num, Local, Global, Func, Unary, Binary, And, Or, Assign, Call, Deref, AddrOf, In, Index, Member, Atomic };

struct Expr;
using ExprP = std::shared_ptr<Expr>;

struct Expr {
    EK kind;
    TypeP type;
    uint64_t value = 0;     // Num: literal, Local: frame offset, Global: address, Func: function index,
                            // Member: field offset
    std::string op;         // Unary / Binary operator
    ExprP a, b;             // operands (Call: a is the callee, Index: a[b])
    std::vector<ExprP> args;
    TypeP test;             // In: the bounded type tested against
    std::string name;       // Local / Global / Func: the identifier; Index / Member: a path for messages
    std::string field;      // Member: the field name
    std::vector<std::string> orders; // Atomic: memory orderings (`op` is the builtin, `args` its operands)
    int line = 0;
};

// ---------- Statements ----------

enum class SK { Block, Decl, Expr, If, While, Return, Env, Asm };

struct Stmt;
using StmtP = std::shared_ptr<Stmt>;

// One scalar of a `{...}` initializer of an array or struct.
struct Init {
    uint64_t offset; // byte offset in the variable
    uint64_t leaf;   // offset of its Leaf (in the first element of every enclosing array)
    TypeP type;      // the scalar's type
    ExprP e;
    std::string path;  // C-style designator, e.g. "[1].x"
};

// One operand of an `asm` statement: a GCC constraint string and a value (an lvalue for outputs).
struct AsmOperand {
    std::string constraint;
    ExprP e;
};

// The environments a function can be specialized for (`for <env> { ... }`). `sim` is the
// interpreter (and C built with -DMMR_SIM); the rest are architectures, as a C preprocessor
// condition. `else` is the fallback for everything else.
inline const std::vector<std::pair<std::string, std::string>>& architectures() {
    static const std::vector<std::pair<std::string, std::string>> a = {
        {"aarch64", "defined(__aarch64__)"},
        {"arm", "defined(__arm__)"},
        {"x86_64", "defined(__x86_64__)"},
        {"x86", "defined(__i386__)"},
        {"riscv64", "defined(__riscv) && __riscv_xlen == 64"},
        {"riscv32", "defined(__riscv) && __riscv_xlen == 32"},
    };
    return a;
}

struct Stmt {
    SK kind;
    ExprP e;                 // Decl: initializer, Expr/If/While/Return: the expression
    std::vector<Init> init;  // Decl of an array or struct: `{...}` initializers (the rest start as 0)
    TypeP type;              // Decl: variable type
    uint64_t addr = 0;       // Decl: frame offset, or absolute address if global
    bool global = false;
    std::string name;        // Decl: variable name
    std::vector<StmtP> body; // Block; Env: one block per specialization
    std::vector<std::string> envs; // Env: each body's environment (`sim`, an architecture, or `else`, last)
    std::vector<std::string> text; // Asm: the template, as adjacent string literals
    std::vector<AsmOperand> outs, ins; // Asm
    std::vector<std::string> clobbers; // Asm
    StmtP then, els;         // If (then/else), While (then = body)
    int line = 0, endLine = 0;
};

// ---------- Program ----------

struct Function {
    std::string name;
    TypeP type;                         // Func type
    std::vector<uint64_t> paramOffsets; // frame offset of each parameter
    std::vector<std::string> paramNames;
    StmtP body;                         // null for builtins
    int line = 0;                       // of the definition
    uint64_t frameSize = 0;
    Summary summary;                    // filled in by the analyzer
};

struct Program {
    std::vector<std::shared_ptr<StructDef>> structs; // in order of definition
    std::vector<Function> funcs;
    std::vector<StmtP> globals; // global variable declarations, run before main
    uint64_t globalsEnd = 0;    // first address after global storage
};
