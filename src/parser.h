#pragma once
// Parser + type checker. Produces a fully typed, name-resolved Program.
// All const/mut/comut rules are enforced here, before anything runs.
#include <algorithm>
#include <map>
#include <set>
#include "ast.h"
#include "lexer.h"

class Parser {
public:
    explicit Parser(std::vector<Token> tokens) : toks(std::move(tokens)) {}

    Program parse() {
        // Every `struct S` in the file makes S a type name everywhere in it, as if typedef'd.
        for (size_t i = 0; i + 1 < toks.size(); i++)
            if (toks[i].text == "struct" && toks[i + 1].kind == Token::Ident && !isBuiltinWord(toks[i + 1]) &&
                !structDefs.count(toks[i + 1].text)) {
                auto d = structDefs[toks[i + 1].text] = std::make_shared<StructDef>();
                d->name = toks[i + 1].text;
                d->line = toks[i + 1].line;
            }
        scopes.emplace_back(); // global scope
        // builtin: void print(uint64_t)
        auto printType = makeType(Type::Func, 0, makeType(Type::Void));
        printType->params.push_back(intType(8));
        addFunction("print", printType);

        while (peek().kind != Token::End) {
            if (is("struct") && (peek(2).text == "{" || peek(2).text == "extends")) {
                structDef();
                continue;
            }
            std::string name;
            TypeP t = validate(declarator(baseType(), &name));
            needName(name);
            if (t->kind == Type::Func) function(name, t);
            else prog.globals.push_back(declaration(t, name));
        }
        prog.globalsEnd = globalTop;
        for (auto& [n, d] : structDefs)
            if (!d->complete) throw std::runtime_error(lineStr(d->line) + ": struct '" + n + "' is never defined");
        return std::move(prog);
    }

private:
    struct Sym {
        enum Kind { Local, Global, Func } kind;
        TypeP type;
        uint64_t value; // frame offset, address, or function index
    };

    std::vector<Token> toks;
    size_t pos = 0;
    Program prog;
    std::vector<std::map<std::string, Sym>> scopes;
    std::vector<std::string> lastParamNames; // names from the most recent parameter list
    int curFn = -1;
    uint64_t frameTop = 0;  // next free local slot in the current function
    uint64_t globalTop = 8; // address 0 stays reserved for null
    std::string curEnv;     // the specialization being parsed (`sim`, an architecture, `else`), or empty
    std::string opaque;     // what makes the current function's effects uncomputable ('asm', atomics), if anything
    std::map<std::string, std::shared_ptr<StructDef>> structDefs;

    // ----- token helpers -----

    const Token& peek(size_t k = 0) const { return toks[std::min(pos + k, toks.size() - 1)]; }
    const Token& next() { return toks[pos++]; }
    bool is(const std::string& s) const { return peek().kind != Token::Num && peek().kind != Token::Str && peek().text == s; }
    bool accept(const std::string& s) { return is(s) ? (pos++, true) : false; }
    void expect(const std::string& s) {
        if (!accept(s)) error("expected '" + s + "' but found '" + peek().text + "'");
    }
    [[noreturn]] void error(const std::string& msg) const {
        throw std::runtime_error(lineStr(peek().line) + ": " + msg);
    }

    static bool isBuiltinWord(const Token& t) {
        static const std::set<std::string> kws = {"void", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "usize_t", "struct",
                                                  "mut", "comut", "volatile", "if", "else", "while", "return", "in", "extends", "ensures", "effects",
                                                  "for", "asm", "atomic"};
        return t.kind == Token::Ident && kws.count(t.text);
    }
    // `struct Foo` is also available as plain `Foo` once Foo has been mentioned.
    bool isTypeName(const Token& t) const {
        static const std::set<std::string> names = {"void", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "usize_t", "struct"};
        return t.kind == Token::Ident && (names.count(t.text) || structDefs.count(t.text));
    }
    bool isKeyword(const Token& t) const { return isBuiltinWord(t) || isTypeName(t); }

    // ----- types & declarators -----

    static TypeP intType(int size) { return makeType(Type::Int, size); }
    static TypeP boundedType(int size, Bound b) {
        TypeP t = intType(size);
        t->bounded = true;
        t->range = b;
        return t;
    }
    static TypeP boolType() { return boundedType(4, Bound::of(0, 1, 1)); }

    uint64_t number() {
        if (peek().kind != Token::Num) error("expected a number but found '" + peek().text + "'");
        return next().value;
    }

    // `lo:hi` or `lo:hi:stride` (the leading ':' is already consumed).
    Bound rangeSpec(int size) {
        uint64_t lo = number();
        expect(":");
        uint64_t hi = number();
        uint64_t stride = accept(":") ? number() : 1;
        if (lo > hi) error("empty range " + std::to_string(lo) + ":" + std::to_string(hi));
        if (stride == 0) error("stride must be positive");
        if (hi > maxOf(size)) error("range " + std::to_string(lo) + ":" + std::to_string(hi) + " does not fit in " + intName(size));
        return Bound::of(lo, hi, stride);
    }

    // `uint32_t`, `uint32_t mut`, `uint32_t:0:10:1 comut`.
    TypeP baseType() {
        if (!isTypeName(peek())) error("expected a type but found '" + peek().text + "'");
        std::string n = next().text;
        if (n == "struct" || structDefs.count(n)) {
            TypeP t = makeType(Type::Struct);
            t->def = structNamed(n == "struct" ? structName() : n);
            qualifiers(t);
            return t;
        }
        TypeP t = n == "void"     ? makeType(Type::Void)
                : n == "uint8_t"  ? intType(1)
                : n == "uint16_t" ? intType(2)
                : n == "uint32_t" ? intType(4)
                                  : intType(8); // uint64_t, usize_t
        if (t->kind == Type::Int && accept(":")) {
            t->bounded = true;
            t->range = rangeSpec(t->size);
            if (is("->")) error("exit ranges are written as 'ensures *p in lo:hi' after the parameter list");
        }
        qualifiers(t);
        return t;
    }

    std::string ident(const std::string& what) {
        if (peek().kind != Token::Ident || isKeyword(peek())) error("expected " + what + " but found '" + peek().text + "'");
        return next().text;
    }

    // After `struct`: a new or known struct name.
    std::string structName() {
        if (peek().kind != Token::Ident || isBuiltinWord(peek())) error("expected a struct name but found '" + peek().text + "'");
        return next().text;
    }

    std::shared_ptr<StructDef> structNamed(const std::string& name) { return structDefs.at(name); } // see parse()

    // The name a declarator found; a struct's name can't be reused.
    void needName(const std::string& name) {
        if (!name.empty()) return;
        if (structDefs.count(peek().text))
            error("'" + peek().text + "' is a struct name, so it can't also name a variable or function");
        error("expected a name but found '" + peek().text + "'");
    }

    // `struct S { fields };` or `struct S extends B { fields };` at the top level. S starts
    // with B's fields, as if B were embedded first with its braces left out.
    void structDef() {
        pos++;
        auto d = structNamed(structName());
        if (d->complete) error("struct '" + d->name + "' is already defined");
        if (accept("extends")) {
            accept("struct");
            std::string bn = structName();
            auto it = structDefs.find(bn);
            if (it == structDefs.end() || !it->second->complete)
                error("struct '" + bn + "' must be defined before a struct can extend it");
            d->base = it->second;
            d->fields = d->base->fields;
            d->size = d->base->size;
            d->inherited = d->fields.size();
        }
        expect("{");
        while (!accept("}")) {
            std::string n;
            TypeP base = baseType();
            TypeP t = validate(declarator(base, &n));
            if (n.empty()) error("expected a field name");
            if (t->kind == Type::Func) error("a field cannot be a function; use a function pointer");
            if (t->comut || (t->kind == Type::Array && t->base->comut))
                error("field '" + n + "' can be 'mut', but 'comut' only applies to what a pointer refers to");
            if (d->field(n))
                error(size_t(d->field(n) - d->fields.data()) < d->inherited ? "field '" + n + "' is already inherited from struct '" + d->base->name + "'"
                                                                            : "duplicate field '" + n + "'");
            expect(";");
            d->fields.push_back({n, t, d->size});
            d->size += storageOf(t);
        }
        expect(";");
        if (d->fields.empty()) error("struct '" + d->name + "' needs at least one field");
        if (d->size >= (1u << 24)) error("struct '" + d->name + "' is too large");
        d->complete = true;
        prog.structs.push_back(d);
    }

    // `mut` or `comut`, and `volatile`, in either order.
    void qualifiers(const TypeP& t) {
        for (;;) {
            if (accept("volatile")) {
                if (t->vol) error("duplicate 'volatile'");
                t->vol = true;
            } else if (accept("atomic")) {
                if (t->atomic) error("duplicate 'atomic'");
                if (t->kind != Type::Int && t->kind != Type::Ptr)
                    error("'atomic' applies to integers and pointers; make the struct's fields atomic instead");
                t->atomic = true;
            } else if (is("mut") || is("comut")) {
                if (t->mut) error("'" + peek().text + "' after '" + (t->comut ? "comut" : "mut") + "'");
                t->mut = true;
                t->comut = next().text == "comut";
            } else {
                return;
            }
        }
    }

    // C declarator around `t`: `x`, `* mut p`, `(* mut f)(uint32_t)`, `g(uint8_t a)`.
    // For abstract declarators (unnamed params) no name is present.
    TypeP declarator(TypeP t, std::string* name) {
        while (accept("*")) {
            t = makeType(Type::Ptr, 8, t);
            qualifiers(t);
        }
        if (is("(") && (peek(1).text == "*" || peek(1).text == "(")) {
            // Nested declarator, e.g. (*f)(...). The suffix after the parens binds
            // first, so skip over the parens, parse it, then come back for the inside.
            size_t inner = ++pos;
            for (int depth = 1; depth; pos++) depth += is("(") - is(")");
            t = suffixes(t);
            size_t after = pos;
            pos = inner;
            t = declarator(t, name);
            expect(")");
            pos = after;
            return t;
        }
        if (peek().kind == Token::Ident && !isKeyword(peek())) *name = next().text;
        return suffixes(t);
    }

    // Optional `[N]` or parameter list turning `ret` into an array or function type.
    TypeP suffixes(TypeP ret) {
        if (accept("[")) {
            uint64_t n = number();
            expect("]");
            if (n == 0) error("an array needs at least one element");
            if (is("[")) error("multi-dimensional arrays are not supported");
            auto a = makeType(Type::Array, 0, ret);
            a->count = n;
            return a;
        }
        if (!accept("(")) return ret;
        if (ret->atomic) error("a function can't return an 'atomic' value");
        auto fn = makeType(Type::Func, 0, ret);
        std::vector<std::string> names;
        if (is("void") && peek(1).text == ")") pos++;
        while (!accept(")")) {
            if (!fn->params.empty()) expect(",");
            std::string n;
            TypeP pt = validate(declarator(baseType(), &n));
            if (pt->comut) error("'comut' only applies to what a pointer or array parameter refers to");
            if (pt->atomic) error("a parameter can't be 'atomic' itself; pass a pointer to the atomic data");
            if (pt->kind == Type::Array) { // passed by reference, like a pointer that keeps its size
                pt = std::make_shared<Type>(*pt);
                pt->ref = true;
            }
            fn->params.push_back(pt);
            names.push_back(n);
        }
        lastParamNames = names;
        fn->names = names;
        for (;;) { // contracts, in either order
            if (fn->ensures.empty() && accept("ensures")) ensures(fn, names);
            else if (!fn->effects && accept("effects")) effects(fn);
            else return fn;
        }
    }

    // `effects (item, ...)`: everything the function may do beyond reading its arguments and
    // frozen data; `effects ()` is none of it. An item is `*p written` / `*p read` (any pointee a
    // parameter refers to: `a[]`, `*s.next`), `g written` / `g read` for a global, `p escapes`,
    // `p escapes into *q`, `p returned`, or `unknown written` / `unknown read` for memory of
    // unknown reach (any global, I/O).
    void effects(const TypeP& fn) {
        Summary d;
        d.retOther = fn->base->kind == Type::Ptr; // a returned pointer may point anywhere
        auto slot = [&](const std::string& label, bool pointee) -> std::optional<RefSlot> {
            for (const RefSlot& r : refSlots(fn))
                if (slotLabel(fn, r.id, pointee) == label) return r;
            return std::nullopt;
        };
        // `*p`, `*s.next`, `a[]`, or (pointee = false) `p`, `s.next`, a global or `unknown`.
        auto place = [&](bool& pointee) {
            pointee = accept("*");
            std::string label = ident("a parameter or global");
            while (accept(".")) label += "." + ident("a field name");
            if (!pointee && accept("[")) expect("]"), label += "[]", pointee = true;
            return pointee && label.back() != ']' ? "*" + label : label;
        };
        expect("(");
        for (bool first = true; !accept(")"); first = false) {
            if (!first) expect(",");
            bool pointee;
            std::string label = place(pointee);
            std::string verb = ident("'written', 'read', 'escapes' or 'returned'");
            bool write = verb == "written", read = verb == "read";
            if (pointee) {
                auto r = slot(label, true);
                if (!r) error("'" + label + "' is not what a parameter points to");
                if (write && !r->pointee->comut) error("'" + label + "' can't be written through: it isn't 'comut'");
                if (write) d.params.insert(r->id);
                else if (read) d.readParams.insert(r->id);
                else error("expected 'written' or 'read' after '" + label + "'");
            } else if (auto r = slot(label, false)) {
                Escape& e = d.escapes[r->id];
                if (verb == "returned") {
                    if (fn->base->kind != Type::Ptr) error("'" + label + "' can't be returned: the function doesn't return a pointer");
                    e.ret = true;
                } else if (verb != "escapes") {
                    error("expected 'escapes' or 'returned' after '" + label + "'; for what it points to, write '*" + label + "'");
                } else if (is("into")) {
                    next();
                    bool p;
                    std::string q = place(p);
                    auto into = p ? slot(q, true) : std::nullopt;
                    if (!into) error("expected a parameter's pointee after 'into', such as '*q'");
                    e.into.insert(into->id);
                } else {
                    e.global = true;
                }
            } else if (label == "unknown") {
                if (write) d.writeUnknown = true;
                else if (read) d.readUnknown = true;
                else error("expected 'written' or 'read' after 'unknown'");
            } else {
                auto it = scopes[0].find(label);
                if (it == scopes[0].end() || it->second.kind != Sym::Global) error("'" + label + "' is not a parameter or a global");
                if (write && !it->second.type->mut) error("global '" + label + "' can't be written: it isn't 'mut'");
                if (write) d.writeGlobals.insert(it->second.value);
                else if (read) d.readGlobals.insert(it->second.value);
                else error("expected 'written' or 'read' after '" + label + "'");
            }
        }
        fn->effects = d;
    }

    // `ensures *p in lo:hi`, or several joined by `&&`, optionally in parentheses.
    void ensures(const TypeP& fn, const std::vector<std::string>& names) {
        bool paren = accept("(");
        do {
            expect("*");
            std::string n = ident("a parameter name");
            auto it = std::find(names.begin(), names.end(), n);
            if (it == names.end()) error("'ensures' names '" + n + "', which is not a parameter");
            size_t i = it - names.begin();
            const TypeP& pt = fn->params[i];
            if (pt->kind != Type::Ptr || pt->base->kind != Type::Int || !pt->base->comut)
                error("'ensures' can only describe '*p' where p is a 'comut' pointer to an integer");
            for (const Cond& c : fn->ensures)
                if (c.param == i) error("'*" + n + "' appears twice in 'ensures'");
            expect("in");
            fn->ensures.push_back({i, true, rangeSpec(pt->base->size)});
        } while (accept("&&"));
        if (paren) expect(")");
        std::sort(fn->ensures.begin(), fn->ensures.end(), [](const Cond& a, const Cond& b) { return a.param < b.param; });
    }

    // Arrays may only hold scalars, pointers and structs, and can't be pointed to or returned.
    // A struct used by value must be complete (a pointer to one doesn't need it yet).
    TypeP validate(const TypeP& t, bool byValue = true) {
        if (t->kind == Type::Void) error("'void' can only be a function's return type");
        if (t->kind == Type::Struct && byValue && !t->def->complete)
            error("struct '" + t->def->name + "' is not defined yet; only a pointer to it can be used here");
        if (t->kind == Type::Array) {
            Type::Kind k = t->base->kind;
            if (k == Type::Func || k == Type::Array) error("invalid array element type");
        }
        if (t->kind == Type::Ptr && t->base->kind == Type::Array)
            error("pointers to whole arrays are not supported; point to an element with &a[i]");
        if (t->kind == Type::Func && t->base->kind == Type::Array) error("a function cannot return an array");
        if (t->kind == Type::Func && t->base->kind == Type::Struct)
            error("a function cannot return a struct; fill one in through a 'comut' pointer parameter");
        if (t->base && t->kind != Type::Func) validate(t->base, t->kind != Type::Ptr);
        if (t->kind == Type::Func) for (auto& p : t->params) validate(p);
        return t;
    }

    // Array-typed expressions only make sense indexed or passed to an array parameter.
    ExprP val(const ExprP& e) {
        if (e->type->kind == Type::Array) error("an array cannot be used as a value; index it, or point to an element with &a[i]");
        if (e->type->kind == Type::Struct)
            error("a struct cannot be used as a value here; use its fields, copy it with '=', or point to it with &");
        return e;
    }

    // Can a value `src` be stored into something of type `dst`?
    void checkAssign(const TypeP& dst, const ExprP& src) {
        const TypeP& s = src->type;
        if (dst->kind == Type::Array) { // only for arguments: an array parameter borrows the caller's array
            if (s->kind != Type::Array || s->count != dst->count || !sameType(dst->base, s->base, false, false))
                error("expected an array " + typeStr(dst) + " but found " + typeStr(s));
            if (s->base->vol && !dst->base->vol) error("cannot pass a 'volatile' array to a parameter that isn't 'volatile'");
            if (s->base->atomic != dst->base->atomic) error("an array parameter must be 'atomic' exactly when the array is");
            bool own = ownStorage(src), writable = own ? s->base->mut : s->base->comut;
            if (dst->base->comut && !writable) error("cannot pass a read-only array to a 'comut' array parameter");
            if (!dst->base->mut && s->base->mut && own) return; // freezes the caller's array for the call
            if (!dst->base->mut && s->base->mut)
                error("cannot pass an array whose elements may change to a frozen array parameter");
            return;
        }
        if (dst->kind == Type::Struct) { // a copy
            if (s->kind != Type::Struct || s->def != dst->def)
                error("expected " + typeStr(withMut(dst, false)) + " but found " + typeStr(withMut(s, false)));
            if (!dangerous(prevLine()))
                for (const Leaf& l : leaves(s))
                    if (l.type->atomic)
                        error("copying a " + typeStr(withMut(s, false)) + " isn't atomic: field '" + l.path.substr(1) +
                              "' is; pass a pointer to it instead");
            return;
        }
        val(src);
        if (dst->kind == Type::Int && s->kind == Type::Int) return; // ints convert freely
        // A .dmmr file is trusted: any pointer may be made from an int or another pointer
        // (e.g. a device register at a fixed address), and turned back into an int.
        bool scalar = [](const TypeP& t) { return t->kind == Type::Int || t->kind == Type::Ptr; }(dst) &&
                      (s->kind == Type::Int || s->kind == Type::Ptr);
        if (scalar && dangerous(prevLine())) return;
        if (dst->kind == Type::Ptr && s->kind == Type::Ptr) {
            const TypeP &d = dst->base, &b = s->base;
            if (d->comut && !b->comut) error("cannot convert a read-only pointer into a 'comut' one");
            if (b->vol && !d->vol) error("cannot convert a pointer to 'volatile' data into one that isn't 'volatile'");
            if (b->atomic != d->atomic)
                error(b->atomic ? "cannot convert a pointer to 'atomic' data into one that isn't 'atomic'"
                                : "cannot convert a pointer to data that isn't 'atomic' into an 'atomic' one");
            if (!d->mut && b->mut && src->kind != EK::AddrOf)
                error("a frozen 'T*' pointer can only be made from &x, which freezes x; this data may still change");
            // Ranges of the pointee are checked by the analyzer, which knows what it points to.
            if (sameType(d, b, false, false)) return;
            if (d->kind == Type::Func && b->kind == Type::Func && d->ensures != b->ensures)
                error("the function's 'ensures' contract doesn't match the pointer type's; it is part of the function's type");
            if (d->kind == Type::Struct && b->kind == Type::Struct && b->def->derivesFrom(d->def.get())) {
                if (d->mut) error("a pointer to struct " + b->def->name + " can only become a frozen 'struct " + d->def->name + "*'");
                return; // the base's fields come first, at the same offsets
            }
        }
        if (dst->kind == Type::Ptr && src->kind == EK::Num && src->value == 0) return; // null
        error("incompatible types in assignment");
    }

    // ----- declarations -----

    int addFunction(const std::string& name, const TypeP& t) {
        auto it = scopes[0].find(name);
        if (it != scopes[0].end() && it->second.kind == Sym::Func) return (int)it->second.value; // prototype seen
        prog.funcs.push_back({name, t, {}, {}, nullptr, 0, 0, {}});
        int idx = (int)prog.funcs.size() - 1;
        scopes[0][name] = {Sym::Func, makeType(Type::Ptr, 8, t), (uint64_t)idx};
        return idx;
    }

    void function(const std::string& name, const TypeP& t) {
        std::vector<std::string> paramNames = lastParamNames;
        int idx = addFunction(name, t);
        if (!sameType(prog.funcs[idx].type, t) || prog.funcs[idx].type->effects != t->effects)
            error("'" + name + "' doesn't match its earlier declaration");
        if (accept(";")) return; // prototype only

        Function& f = prog.funcs[idx];
        int line = prevLine();
        f.type = t;
        f.line = prevLine();
        f.paramNames = paramNames;
        f.paramOffsets.clear();
        curFn = idx;
        frameTop = 0;
        scopes.emplace_back();
        for (size_t i = 0; i < t->params.size(); i++) {
            f.paramOffsets.push_back(frameTop);
            scopes.back()[paramNames[i]] = {Sym::Local, t->params[i], frameTop};
            frameTop += storageOf(t->params[i]); // a struct is copied in whole
        }
        opaque.clear();
        StmtP body;
        if (is("for")) body = specializations(name);
        else expect("{"), body = block();
        scopes.pop_back();
        if (!opaque.empty() && !t->effects)
            throw std::runtime_error(lineStr(line) + ": '" + name + "' uses " + opaque + ", so it must declare what it does with 'effects (...)'");
        prog.funcs[idx].body = body;
        prog.funcs[idx].frameSize = frameTop;
        curFn = -1;
    }

    // `for <env> { ... } ... else { ... }`: one body per environment, chosen like an
    // #if/#elif/#else chain (the interpreter takes `sim`, or else `else`). The function's body
    // is a block holding one Env statement; the analyzer checks every body.
    StmtP specializations(const std::string& fname) {
        auto outer = stmt(SK::Block), env = stmt(SK::Env);
        auto arm = [&](const std::string& e) {
            curEnv = e;
            expect("{");
            env->body.push_back(block());
            env->envs.push_back(e);
        };
        while (accept("for")) {
            std::string e = peek().text;
            bool known = e == "sim";
            for (auto& a : architectures()) known |= a.first == e;
            if (!known) {
                std::string list;
                for (auto& a : architectures()) list += ", " + a.first;
                error("unknown environment '" + e + "'; expected 'sim' (the interpreter)" + list);
            }
            if (std::find(env->envs.begin(), env->envs.end(), e) != env->envs.end())
                error("'" + fname + "' already has a body for '" + e + "'");
            pos++;
            arm(e);
        }
        if (accept("else")) arm("else");
        curEnv.clear();
        outer->body.push_back(env);
        outer->endLine = prevLine();
        return outer;
    }

    // `asm("template" : "=r"(out), ... : "r"(in), ... : "clobber", ...);`, GCC's extended asm.
    // Only in a .dmmr file, and only in an architecture's body, so the interpreter never meets
    // one. It is always volatile: it is there for what it does, not for a value.
    StmtP asmStatement() {
        auto s = stmt(SK::Asm);
        if (!dangerous(s->line)) error("inline 'asm' is only allowed in a .dmmr file");
        if (curEnv.empty() || curEnv == "sim" || curEnv == "else")
            error("'asm' only belongs in an architecture's body, such as 'for aarch64 { ... }'; the 'sim' and 'else' bodies must be plain micromer");
        opaque = "'asm'";
        accept("volatile");
        expect("(");
        if (peek().kind != Token::Str) error("expected the assembly template as a string");
        while (peek().kind == Token::Str) s->text.push_back(next().text);
        auto operands = [&](std::vector<AsmOperand>& out, bool output) {
            if (peek().kind != Token::Str) return; // an empty list
            do {
                if (peek().kind != Token::Str) error("expected a constraint string such as \"r\"");
                std::string c = next().text;
                expect("(");
                ExprP e = val(expr());
                expect(")");
                if (e->type->kind != Type::Int && e->type->kind != Type::Ptr) error("an 'asm' operand must be an integer or a pointer");
                if (output) {
                    if (c.empty() || (c[0] != '=' && c[0] != '+')) error("an output constraint starts with '=' or '+', such as \"=r\"");
                    if (!isLvalue(e)) error("an 'asm' output must be something that can be assigned");
                    if (!writable(e)) error("an 'asm' output must be writable ('mut', or a 'comut' pointee)");
                }
                out.push_back({c, e});
            } while (accept(","));
        };
        if (accept(":")) {
            operands(s->outs, true);
            if (accept(":")) {
                operands(s->ins, false);
                if (accept(":") && peek().kind == Token::Str)
                    do {
                        if (peek().kind != Token::Str) error("expected a clobber string such as \"memory\"");
                        s->clobbers.push_back(next().text);
                    } while (accept(","));
            }
        }
        expect(")");
        expect(";");
        return s;
    }

    // Variable declaration; type and name are already parsed.
    StmtP declaration(const TypeP& t, const std::string& name) {
        auto s = std::make_shared<Stmt>();
        s->kind = SK::Decl;
        s->type = t;
        s->name = name;
        s->line = prevLine();
        if (t->comut || (t->kind == Type::Array && t->base->comut))
            error("'comut' only applies to what a pointer or array parameter refers to; use 'mut' for variables");
        if (accept("=")) {
            if (t->kind == Type::Array || (t->kind == Type::Struct && is("{"))) {
                initializer(t, 0, 0, "", s->init);
            } else {
                s->e = full(expr());
                checkAssign(t, s->e);
            }
        }
        expect(";");
        s->global = scopes.size() == 1;
        uint64_t& top = s->global ? globalTop : frameTop;
        s->addr = top;
        top += storageOf(t); // whole 8-byte slots; arrays take as many as they need
        scopes.back()[name] = {s->global ? Sym::Global : Sym::Local, t, s->addr};
        return s;
    }

    // `{...}` for an array or struct, one entry per scalar; nested aggregates need their own
    // braces. `leaf` is the offset within the first element of every enclosing array.
    void initializer(const TypeP& t, uint64_t off, uint64_t leaf, const std::string& path, std::vector<Init>& out) {
        if (t->kind != Type::Array && t->kind != Type::Struct) {
            ExprP e = full(assignment());
            checkAssign(t, e);
            out.push_back({off, leaf, t, e, path});
            return;
        }
        expect("{");
        size_t max = t->kind == Type::Array ? t->count : t->def->fields.size();
        for (size_t n = 0; !accept("}"); n++) {
            if (n) expect(",");
            if (n >= max) { // count the rest for the message
                size_t total = n + 1;
                for (int depth = 0; !(depth == 0 && is("}")) && peek().kind != Token::End; pos++) {
                    depth += is("{") - is("}");
                    total += depth == 0 && is(",");
                }
                error("too many initializers for " + typeStr(withMut(t, false)) + " (" + std::to_string(total) + ")");
            }
            if (t->kind == Type::Array) {
                initializer(t->base, off + n * sizeOf(t->base), leaf, path + "[" + std::to_string(n) + "]", out);
            } else {
                const Field& f = t->def->fields[n];
                initializer(f.type, off + f.offset, leaf + f.offset, path + "." + f.name, out);
            }
        }
    }

    // ----- statements -----

    int prevLine() const { return toks[pos ? pos - 1 : 0].line; }

    StmtP stmt(SK kind) {
        auto s = std::make_shared<Stmt>();
        s->kind = kind;
        s->line = prevLine();
        return s;
    }

    // Called after the opening '{'.
    StmtP block() {
        auto s = stmt(SK::Block);
        scopes.emplace_back();
        while (!accept("}")) s->body.push_back(statement());
        s->endLine = prevLine();
        scopes.pop_back();
        return s;
    }

    StmtP statement() {
        if (accept("{")) return block();
        if (accept("asm")) return asmStatement();
        if (accept("if")) {
            auto s = stmt(SK::If);
            expect("(");
            s->e = full(val(expr()));
            expect(")");
            s->then = statement();
            if (accept("else")) s->els = statement();
            return s;
        }
        if (accept("while")) {
            auto s = stmt(SK::While);
            expect("(");
            s->e = full(val(expr()));
            expect(")");
            s->then = statement();
            return s;
        }
        if (accept("return")) {
            auto s = stmt(SK::Return);
            TypeP ret = prog.funcs[curFn].type->base;
            if (!is(";")) {
                s->e = full(expr());
                if (ret->kind == Type::Void) error("void function cannot return a value");
                checkAssign(ret, s->e);
            }
            expect(";");
            return s;
        }
        if (isTypeName(peek())) {
            std::string name;
            TypeP t = validate(declarator(baseType(), &name));
            needName(name);
            return declaration(t, name);
        }
        auto s = stmt(SK::Expr);
        s->line = peek().line;
        s->e = full(expr());
        expect(";");
        return s;
    }

    // ----- expressions -----

    ExprP mk(EK kind, TypeP type, ExprP a = nullptr, ExprP b = nullptr) const {
        auto e = std::make_shared<Expr>();
        e->kind = kind;
        e->type = std::move(type);
        e->a = std::move(a);
        e->b = std::move(b);
        e->line = prevLine();
        return e;
    }

    static bool isLvalue(const ExprP& e) { return isLvalue(e.get()); }
    static bool isLvalue(const Expr* e) {
        if (e->kind == EK::Member) return isLvalue(e->a.get());
        return e->kind == EK::Local || e->kind == EK::Global || e->kind == EK::Deref || e->kind == EK::Index;
    }

    // Is e (part of) a variable of this function or a global, rather than something reached
    // through a pointer or an array parameter?
    static bool ownStorage(const ExprP& e) {
        if (e->kind == EK::Local || e->kind == EK::Global) return !e->type->ref;
        if (e->kind == EK::Index || e->kind == EK::Member) return ownStorage(e->a);
        return false;
    }

    // Variables (and their elements and fields) are written through their own name if `mut`;
    // pointees and array parameters only if `comut`.
    static bool writable(const ExprP& e) { return ownStorage(e) ? e->type->mut : e->type->comut; }

    ExprP expr() { return assignment(); }

    // A whole expression. Outside a .dmmr file, atomic data may only have its address taken:
    // the analyzer never sees its value, so it can't hold a stale one while other threads
    // change it.
    ExprP full(const ExprP& e) {
        atomics(e.get(), false);
        return e;
    }
    void atomics(const Expr* e, bool addressed) {
        if (!e) return;
        if (!addressed && e->type && e->type->atomic && isLvalue(e) && !dangerous(e->line)) {
            std::string how = e->name.empty() ? "take its address" : "take its address (&" + e->name + ")";
            throw std::runtime_error(lineStr(e->line) + ": " + (e->name.empty() ? "this value" : "'" + e->name + "'") +
                                     " is atomic; outside a .dmmr file you can only " + how + " and pass it to trusted code");
        }
        atomics(e->a.get(), e->kind == EK::AddrOf);
        atomics(e->b.get(), false);
        for (auto& x : e->args) atomics(x.get(), false);
    }

    // The atomic builtins, for .dmmr code: load(p, o), store(p, v, o), exchange(p, v, o),
    // cas(p, &expected, desired, o_success, o_failure), fetch_add/sub/and/or/xor(p, v, o) and
    // fence(o), with C11's orderings. They are names, not keywords: a declaration wins.
    static bool isAtomicBuiltin(const std::string& n) {
        static const std::set<std::string> ops = {"load", "store", "exchange", "cas", "fetch_add", "fetch_sub",
                                                  "fetch_and", "fetch_or", "fetch_xor", "fence"};
        return ops.count(n) > 0;
    }
    ExprP atomicBuiltin(const std::string& op, int line) {
        if (!dangerous(line))
            error("'" + op + "' is an atomic operation, which is only allowed in a .dmmr file; pass the atomic's address to trusted code");
        if (curFn >= 0) opaque = "atomic operations";
        auto e = mk(EK::Atomic, makeType(Type::Void));
        e->op = op;
        auto order = [&](const std::set<std::string>& ok) {
            static const std::set<std::string> all = {"relaxed", "acquire", "release", "acq_rel", "seq_cst"};
            std::string o = peek().text;
            if (!all.count(o)) error("expected a memory ordering (relaxed, acquire, release, acq_rel or seq_cst) but found '" + o + "'");
            if (!ok.count(o)) error("'" + o + "' isn't a valid ordering for '" + op + "'");
            pos++;
            e->orders.push_back(o);
        };
        static const std::set<std::string> any = {"relaxed", "acquire", "release", "acq_rel", "seq_cst"};
        expect("(");
        if (op == "fence") {
            order(any);
            expect(")");
            return e;
        }
        ExprP p = val(assignment());
        if (p->type->kind != Type::Ptr || !p->type->base->atomic)
            error("the first operand of '" + op + "' must be a pointer to 'atomic' data");
        TypeP t = std::make_shared<Type>(*p->type->base); // the value's type
        t->atomic = t->mut = t->comut = false;
        e->args.push_back(p);
        if (op != "load" && !p->type->base->comut) error("'" + op + "' writes, so it needs a 'comut' pointer");
        if (op.compare(0, 6, "fetch_") == 0 && t->kind != Type::Int) error("'" + op + "' needs an atomic integer");
        if (op == "cas") {
            expect(",");
            ExprP x = val(assignment());
            if (x->type->kind != Type::Ptr || x->type->base->atomic || !x->type->base->comut ||
                !sameType(withMut(x->type->base, false), t, false, false))
                error("the second operand of 'cas' must be a 'comut' pointer to the expected " + typeStr(t) + " (not atomic)");
            e->args.push_back(x);
        }
        if (op != "load") {
            expect(",");
            ExprP v = assignment();
            checkAssign(t, v);
            e->args.push_back(v);
        }
        expect(",");
        if (op == "load") order({"relaxed", "acquire", "seq_cst"});
        else if (op == "store") order({"relaxed", "release", "seq_cst"});
        else order(any);
        if (op == "cas") { // on failure it only loads, and can't be stronger than on success
            expect(",");
            order({"relaxed", "acquire", "seq_cst"});
            const std::string &ok = e->orders[0], &fail = e->orders[1];
            if ((fail == "acquire" && !acquires(ok)) || (fail == "seq_cst" && ok != "seq_cst"))
                error("the failure ordering '" + fail + "' of 'cas' can't be stronger than its success ordering '" + ok + "'");
        }
        expect(")");
        e->type = op == "store" ? makeType(Type::Void) : op == "cas" ? boolType() : t;
        return e;
    }

    ExprP assignment() {
        ExprP lhs = binary(0);
        if (!accept("=")) return lhs;
        ExprP rhs = assignment();
        if (lhs->type->kind == Type::Array) error("arrays cannot be assigned; assign their elements");
        if (lhs->type->kind == Type::Struct && writable(lhs))
            for (const Leaf& l : leaves(lhs->type))
                if (!(ownStorage(lhs) ? l.type->mut : l.type->comut))
                    error("cannot assign a whole " + typeStr(withMut(lhs->type, false)) + ": field '" + l.path.substr(1) +
                          "' is not 'mut'");
        if (!isLvalue(lhs)) error("left side of '=' is not assignable");
        if (!writable(lhs))
            error(!ownStorage(lhs)
                      ? "cannot write through a read-only view (make the pointee 'comut')"
                      : "cannot assign to a const value (declare it 'mut')");
        checkAssign(lhs->type, rhs);
        return mk(EK::Assign, withMut(lhs->type, false), lhs, rhs);
    }

    ExprP binary(size_t level) {
        static const std::vector<std::vector<std::string>> levels = {
            {"||"}, {"&&"}, {"|"}, {"^"}, {"&"}, {"==", "!="}, {"<", "<=", ">", ">=", "in"},
            {"<<", ">>"}, {"+", "-"}, {"*", "/", "%"}};
        if (level == levels.size()) return unary();
        ExprP lhs = binary(level + 1);
        for (;;) {
            std::string op;
            for (auto& o : levels[level]) if (is(o)) op = o;
            if (op.empty()) return lhs;
            pos++;
            if (op == "in") { // range test: `x in 0:10` or `x in 0:10:2`, at x's width
                if (lhs->type->kind != Type::Int) error("'in' needs an integer on its left");
                if (peek().kind != Token::Num)
                    error("'in' takes a range such as 0:10 or 0:10:2; the width comes from the value tested");
                TypeP t = boundedType(lhs->type->size, rangeSpec(lhs->type->size));
                lhs = mk(EK::In, boolType(), lhs);
                lhs->test = t;
                continue;
            }
            lhs = makeBinary(op, lhs, binary(level + 1));
        }
    }

    ExprP makeBinary(const std::string& op, ExprP a, ExprP b) {
        static const std::set<std::string> cmp = {"==", "!=", "<", "<=", ">", ">="};
        static const std::set<std::string> numeric = {"+", "-", "*", "/", "%"};
        val(a), val(b);
        if (op == "&&" || op == "||") return mk(op == "&&" ? EK::And : EK::Or, boolType(), a, b);
        bool pa = a->type->kind == Type::Ptr, pb = b->type->kind == Type::Ptr;
        TypeP t;
        if (cmp.count(op)) t = boolType();
        else if (!pa && !pb) {
            t = intType(std::max(a->type->size, b->type->size));
            // Arithmetic on two bounded values is numeric (checked); anything else is bit-level.
            t->bounded = numeric.count(op) && a->type->bounded && b->type->bounded;
            if (t->bounded) t->range = Bound::full(t->size);
        }
        else error("pointer arithmetic is not supported; use an array and index it");
        auto e = mk(EK::Binary, t, a, b);
        e->op = op;
        return e;
    }

    ExprP deref(const ExprP& p) {
        if (p->type->kind != Type::Ptr) error("cannot dereference a non-pointer");
        if (p->type->base->kind == Type::Func) return p; // *f is just f
        return mk(EK::Deref, p->type->base, p);
    }

    ExprP unary() {
        for (const char* op : {"-", "~", "!"}) {
            if (accept(op)) {
                ExprP a = val(unary());
                TypeP t = std::string(op) == "!"        ? boolType()
                        : a->type->kind == Type::Int ? intType(a->type->size) // bit-level, never bounded
                                                     : withMut(a->type, false);
                auto e = mk(EK::Unary, t, a);
                e->op = op;
                return e;
            }
        }
        if (accept("*")) return deref(unary());
        if (accept("&")) {
            ExprP a = unary();
            if (a->kind == EK::Func) return a; // &f is just f
            if (a->type->kind == Type::Array) error("cannot take the address of a whole array; use &a[i]");
            if (!isLvalue(a)) error("cannot take the address of this expression");
            TypeP pt = a->type;
            if (ownStorage(a)) { // own storage: writable if mut
                pt = std::make_shared<Type>(*pt);
                pt->comut = pt->mut;
            }
            return mk(EK::AddrOf, makeType(Type::Ptr, 8, pt), a);
        }
        if (is("(") && isTypeName(peek(1))) error("casts are not supported");
        return postfix();
    }

    ExprP postfix() {
        ExprP e = primary();
        for (;;) {
            if (accept("(")) {
                if (e->type->kind != Type::Ptr || e->type->base->kind != Type::Func) error("called object is not a function");
                TypeP fn = e->type->base;
                auto call = mk(EK::Call, withMut(fn->base, false), e);
                while (!accept(")")) {
                    if (!call->args.empty()) expect(",");
                    call->args.push_back(assignment());
                }
                if (call->args.size() != fn->params.size()) error("wrong number of arguments");
                for (size_t i = 0; i < fn->params.size(); i++) checkAssign(fn->params[i], call->args[i]);
                e = call;
            } else if (accept("[")) {
                ExprP idx = val(expr());
                expect("]");
                if (e->type->kind == Type::Array) { // bounds-checked by the analyzer
                    if (idx->type->kind != Type::Int) error("an array index must be an integer");
                    std::string name = e->name;
                    e = mk(EK::Index, e->type->base, e, idx);
                    e->name = name + "[]";
                } else {
                    error("only arrays can be indexed; pointer arithmetic is not supported");
                }
            } else if (is(".") || is("->")) {
                bool arrow = next().text == "->";
                if (arrow && (e->type->kind != Type::Ptr || e->type->base->kind != Type::Struct))
                    error("'->' needs a pointer to a struct");
                ExprP obj = arrow ? deref(e) : e;
                if (obj->type->kind != Type::Struct) error("'.' needs a struct; for a pointer to one, use '->'");
                if (!obj->type->def->complete) error("struct '" + obj->type->def->name + "' is not defined yet");
                if (!isLvalue(obj)) error("can only access fields of a struct variable, element or pointee");
                std::string n = ident("a field name");
                const Field* f = obj->type->def->field(n);
                if (!f) error(typeStr(withMut(obj->type, false)) + " has no field '" + n + "'");
                std::string base = arrow ? e->name : obj->name;
                e = mk(EK::Member, fieldIn(f->type, obj->type), obj);
                e->value = f->offset;
                e->field = n;
                e->name = (base.empty() ? "(...)" : base) + (arrow ? "->" : ".") + n;
            } else {
                return e;
            }
        }
    }

    ExprP primary() {
        if (peek().kind == Token::Num) {
            uint64_t v = next().value;
            auto e = mk(EK::Num, boundedType(8, Bound::single(v)));
            e->value = v;
            return e;
        }
        if (accept("(")) {
            ExprP e = expr();
            expect(")");
            return e;
        }
        if (peek().kind == Token::Ident && !isKeyword(peek())) {
            std::string name = next().text;
            for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
                auto found = it->find(name);
                if (found == it->end()) continue;
                const Sym& s = found->second;
                auto e = mk(s.kind == Sym::Local ? EK::Local : s.kind == Sym::Global ? EK::Global : EK::Func, s.type);
                e->value = s.value;
                e->name = name;
                return e;
            }
            if (isAtomicBuiltin(name) && is("(")) return atomicBuiltin(name, prevLine());
            pos--;
            error("undeclared identifier '" + name + "'");
        }
        error("unexpected '" + peek().text + "'");
    }
};
