#pragma once
// Tree-walking interpreter over a flat, byte-addressed memory.
// Layout: [0, 8) null | globals | stack (grows up).
#include <cstdio>
#include <cstring>
#include "ast.h"

class Interpreter {
public:
    explicit Interpreter(const Program& p) : prog(p), mem(1 << 20), sp(p.globalsEnd) {}

    uint64_t run() {
        uint64_t unused;
        for (auto& g : prog.globals) exec(g.get(), unused);
        for (size_t i = 0; i < prog.funcs.size(); i++)
            if (prog.funcs[i].name == "main") return call(i, {});
        throw std::runtime_error("no main function");
    }

private:
    // Function pointers are tagged function indices, so they can't collide with data addresses.
    static constexpr uint64_t FUNC_TAG = 1ull << 62;

    const Program& prog;
    std::vector<uint8_t> mem;
    std::map<uint64_t, uint8_t> device; // memory outside `mem`
    uint64_t fp = 0, sp;

    static uint64_t mask(uint64_t v, int size) { return size >= 8 ? v : v & ((1ull << (8 * size)) - 1); }

    void check(uint64_t addr, int size) const {
        if (addr < 8 || addr + size < addr) throw std::runtime_error("invalid memory access at " + std::to_string(addr));
    }
    // Addresses past our memory can only come from a .dmmr file (a device register, say):
    // they read back what was last written there, or 0.
    uint8_t& byte(uint64_t addr) { return addr < mem.size() ? mem[addr] : device[addr]; }
    uint8_t byteAt(uint64_t addr) const {
        if (addr < mem.size()) return mem[addr];
        auto it = device.find(addr);
        return it == device.end() ? 0 : it->second;
    }
    uint64_t load(uint64_t addr, int size) const {
        check(addr, size);
        uint64_t v = 0;
        if (addr + size <= mem.size()) std::memcpy(&v, &mem[addr], size); // assumes a little-endian host
        else for (int i = 0; i < size; i++) v |= uint64_t(byteAt(addr + i)) << (8 * i);
        return v;
    }
    void store(uint64_t addr, int size, uint64_t v) {
        check(addr, size);
        if (addr + size <= mem.size()) std::memcpy(&mem[addr], &v, size);
        else for (int i = 0; i < size; i++) byte(addr + i) = uint8_t(v >> (8 * i));
    }

    void copy(uint64_t dst, uint64_t src, int n) {
        check(dst, n), check(src, n);
        if (dst + n <= mem.size() && src + n <= mem.size()) std::memmove(&mem[dst], &mem[src], n);
        else for (int i = 0; i < n; i++) store(dst + i, 1, load(src + i, 1));
    }

    uint64_t call(size_t idx, const std::vector<uint64_t>& args) {
        const Function& f = prog.funcs[idx];
        if (!f.body) { // builtin print
            std::printf("%llu\n", (unsigned long long)args[0]);
            return 0;
        }
        uint64_t savedFp = fp, savedSp = sp;
        fp = sp;
        sp += f.frameSize;
        if (sp > mem.size()) throw std::runtime_error("stack overflow");
        for (size_t i = 0; i < args.size(); i++) {
            const TypeP& pt = f.type->params[i];
            if (pt->kind == Type::Struct) copy(fp + f.paramOffsets[i], args[i], (int)storageOf(pt)); // args[i] is its address
            else store(fp + f.paramOffsets[i], sizeOf(pt), args[i]);
        }
        uint64_t ret = 0;
        exec(f.body.get(), ret);
        fp = savedFp;
        sp = savedSp;
        return f.type->base->kind == Type::Void ? 0 : mask(ret, sizeOf(f.type->base));
    }

    // Returns true if a `return` was executed.
    bool exec(const Stmt* s, uint64_t& ret) {
        switch (s->kind) {
        case SK::Block:
            for (auto& c : s->body) if (exec(c.get(), ret)) return true;
            return false;
        case SK::Decl: {
            uint64_t addr = s->global ? s->addr : fp + s->addr;
            if (s->type->kind == Type::Array || s->type->kind == Type::Struct) {
                int n = (int)storageOf(s->type);
                check(addr, n);
                std::memset(&mem[addr], 0, n);
                if (s->e) copy(addr, eval(s->e.get()), n);
                for (auto& in : s->init) store(addr + in.offset, sizeOf(in.type), eval(in.e.get()));
            } else {
                store(addr, sizeOf(s->type), s->e ? eval(s->e.get()) : 0);
            }
            return false;
        }
        case SK::Expr:
            eval(s->e.get());
            return false;
        case SK::If:
            if (eval(s->e.get())) return exec(s->then.get(), ret);
            return s->els && exec(s->els.get(), ret);
        case SK::While:
            while (eval(s->e.get())) if (exec(s->then.get(), ret)) return true;
            return false;
        case SK::Return:
            ret = s->e ? eval(s->e.get()) : 0;
            return true;
        case SK::Env: { // the simulator's own body, or else the portable fallback
            for (const char* want : {"sim", "else"})
                for (size_t i = 0; i < s->envs.size(); i++)
                    if (s->envs[i] == want) return exec(s->body[i].get(), ret);
            throw std::runtime_error(lineStr(s->line) + ": this function has no body for the interpreter; add 'for sim { ... }' or 'else { ... }'");
        }
        case SK::Asm: throw std::runtime_error("inline assembly can't run in the interpreter"); // only in architecture bodies
        }
        return false;
    }

    uint64_t address(const Expr* e) {
        switch (e->kind) {
        case EK::Local: return fp + e->value;
        case EK::Global: return e->value;
        case EK::Deref: return eval(e->a.get());
        case EK::Index: {
            uint64_t base = eval(e->a.get()), i = eval(e->b.get());
            if (i >= e->a->type->count) throw std::runtime_error("array index " + std::to_string(i) + " out of bounds");
            return base + i * sizeOf(e->type);
        }
        case EK::Member: return address(e->a.get()) + e->value;
        default: throw std::runtime_error("not an lvalue");
        }
    }

    uint64_t eval(const Expr* e) {
        int size = sizeOf(e->type);
        switch (e->kind) {
        case EK::Num: return e->value;
        case EK::Func: return FUNC_TAG | e->value;
        case EK::Local:
        case EK::Global:
        case EK::Deref:
        case EK::Index:
        case EK::Member:
            if (e->type->kind == Type::Array) // an array evaluates to its first element's address
                return e->type->ref ? load(address(e), 8) : address(e);
            if (e->type->kind == Type::Struct) return address(e); // and a struct to its own
            return load(address(e), size);
        case EK::AddrOf: return address(e->a.get());
        case EK::And: return eval(e->a.get()) && eval(e->b.get());
        case EK::Or: return eval(e->a.get()) || eval(e->b.get());
        case EK::Assign: {
            uint64_t addr = address(e->a.get());
            if (e->type->kind == Type::Struct) {
                copy(addr, eval(e->b.get()), size);
                return addr;
            }
            uint64_t v = mask(eval(e->b.get()), size);
            store(addr, size, v);
            return v;
        }
        case EK::Unary: {
            uint64_t v = eval(e->a.get());
            if (e->op == "-") return mask(-v, size);
            if (e->op == "~") return mask(~v, size);
            return !v;
        }
        case EK::Call: {
            uint64_t fn = eval(e->a.get());
            std::vector<uint64_t> args;
            for (auto& a : e->args) args.push_back(eval(a.get()));
            if (!(fn & FUNC_TAG)) throw std::runtime_error("call through invalid function pointer");
            return call(fn & ~FUNC_TAG, args);
        }
        case EK::Binary: return binary(e);
        case EK::Atomic: return atomic(e);
        case EK::In: return e->test->range.contains(eval(e->a.get()));
        }
        return 0;
    }

    // Single-threaded, so every atomic operation is just the operation. Operands are evaluated
    // first, like a call's arguments.
    uint64_t atomic(const Expr* e) {
        if (e->op == "fence") return 0;
        std::vector<uint64_t> a;
        for (auto& x : e->args) a.push_back(eval(x.get()));
        int size = sizeOf(e->args[0]->type->base);
        uint64_t p = a[0], old = load(p, size);
        const std::string& op = e->op;
        if (op == "load") return old;
        if (op == "cas") {
            if (old == load(a[1], size)) return store(p, size, mask(a[2], size)), 1;
            store(a[1], size, old); // the value seen instead
            return 0;
        }
        uint64_t v = a[1];
        uint64_t r = op == "fetch_add" ? old + v : op == "fetch_sub" ? old - v : op == "fetch_and" ? old & v
                   : op == "fetch_or"  ? old | v : op == "fetch_xor" ? old ^ v : v; // store, exchange
        store(p, size, mask(r, size));
        return op == "store" ? 0 : old;
    }

    uint64_t binary(const Expr* e) {
        uint64_t x = eval(e->a.get()), y = eval(e->b.get());
        const std::string& op = e->op;

        uint64_t r;
        if (op == "+") r = x + y;
        else if (op == "-") r = x - y;
        else if (op == "*") r = x * y;
        else if (op == "/" || op == "%") {
            if (y == 0) throw std::runtime_error("division by zero");
            r = op == "/" ? x / y : x % y;
        }
        else if (op == "&") r = x & y;
        else if (op == "|") r = x | y;
        else if (op == "^") r = x ^ y;
        else if (op == "<<") r = x << (y & 63);
        else if (op == ">>") r = x >> (y & 63);
        else if (op == "==") r = x == y;
        else if (op == "!=") r = x != y;
        else if (op == "<") r = x < y;
        else if (op == "<=") r = x <= y;
        else if (op == ">") r = x > y;
        else r = x >= y;
        return mask(r, sizeOf(e->type));
    }
};
