#pragma once
// Strided intervals: the abstract domain for bounded uints.
// A Bound {lo, hi, stride} stands for the set {lo, lo+stride, lo+2*stride, ..., hi}.
// Bounds are kept normalized: hi - lo is a multiple of stride, and stride == 0
// exactly when the set is a single value (lo == hi).
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <optional>
#include <string>

using u128 = unsigned __int128;

inline uint64_t maxOf(int size) { return size >= 8 ? UINT64_MAX : (1ull << (8 * size)) - 1; }

struct Bound {
    uint64_t lo = 0, hi = 0, stride = 0;

    // Requires lo <= hi.
    static Bound of(uint64_t lo, uint64_t hi, uint64_t stride) {
        Bound b{lo, hi, stride ? stride : 1};
        b.hi = b.lo + (b.hi - b.lo) / b.stride * b.stride;
        if (b.lo == b.hi) b.stride = 0;
        return b;
    }
    static Bound single(uint64_t v) { return {v, v, 0}; }
    static Bound full(int size) { return of(0, maxOf(size), 1); }

    bool isSingle() const { return lo == hi; }
    bool contains(uint64_t v) const { return v >= lo && v <= hi && (stride == 0 || (v - lo) % stride == 0); }
    // Every value of *this is also a value of o.
    bool subsetOf(const Bound& o) const {
        if (lo < o.lo || hi > o.hi) return false;
        return o.stride == 0 || ((lo - o.lo) % o.stride == 0 && stride % o.stride == 0);
    }
    // Number of values, as a double (only used to rank candidate conditions).
    double count() const { return stride ? double((hi - lo) / stride) + 1 : 1; }
    bool operator==(const Bound& o) const { return lo == o.lo && hi == o.hi && stride == o.stride; }
    bool operator!=(const Bound& o) const { return !(*this == o); }
};

inline std::string rangeStr(const Bound& b) {
    return std::to_string(b.lo) + ":" + std::to_string(b.hi) + ":" + std::to_string(b.stride ? b.stride : 1);
}

// Smallest bound containing both.
inline Bound join(const Bound& a, const Bound& b) {
    uint64_t d = a.lo > b.lo ? a.lo - b.lo : b.lo - a.lo;
    return Bound::of(std::min(a.lo, b.lo), std::max(a.hi, b.hi), std::gcd(std::gcd(a.stride, b.stride), d));
}

inline u128 modInverse(u128 a, u128 m) {
    if (m == 1) return 0;
    __int128 t = 0, nt = 1, r = (__int128)m, nr = (__int128)a;
    while (nr) {
        __int128 q = r / nr, tmp = t - q * nt;
        t = nt, nt = tmp;
        tmp = r - q * nr;
        r = nr, nr = tmp;
    }
    return (u128)(t < 0 ? t + (__int128)m : t);
}

// Exact intersection (strided intervals are closed under it); nullopt if empty.
inline std::optional<Bound> meet(const Bound& a, const Bound& b) {
    if (a.subsetOf(b)) return a;
    if (b.subsetOf(a)) return b;
    uint64_t L = std::max(a.lo, b.lo), H = std::min(a.hi, b.hi);
    if (L > H || a.stride == 0 || b.stride == 0) return std::nullopt;
    // Chinese remainder: x = a.lo + s1*k with x ≡ b.lo (mod s2).
    u128 s1 = a.stride, s2 = b.stride, g = std::gcd(a.stride, b.stride), m = s2 / g;
    u128 diff = b.lo >= a.lo ? (b.lo - a.lo) % s2 : (s2 - (a.lo - b.lo) % s2) % s2;
    if (diff % g) return std::nullopt;
    u128 k = (diff / g) % m * modInverse((s1 / g) % m, m) % m;
    u128 step = s1 / g * s2, x = a.lo + s1 * k;
    u128 first = x >= L ? x - (x - L) / step * step : x + (L - x + step - 1) / step * step;
    if (first > H) return std::nullopt;
    u128 last = first + (H - first) / step * step;
    return Bound::of((uint64_t)first, (uint64_t)last, first == last ? 0 : (uint64_t)step);
}

// Values of b that are <= h / >= l.
inline std::optional<Bound> clampHi(const Bound& b, uint64_t h) {
    if (h < b.lo) return std::nullopt;
    return h >= b.hi ? b : Bound::of(b.lo, h, b.stride);
}
inline std::optional<Bound> clampLo(const Bound& b, uint64_t l) {
    if (l > b.hi) return std::nullopt;
    if (l <= b.lo) return b;
    u128 n = b.lo + ((u128)(l - b.lo) + b.stride - 1) / b.stride * b.stride;
    if (n > b.hi) return std::nullopt;
    return Bound::of((uint64_t)n, b.hi, b.stride);
}
// b without the value v (only exact when v is an endpoint).
inline std::optional<Bound> without(const Bound& b, uint64_t v) {
    if (b.isSingle()) return b.lo == v ? std::nullopt : std::optional<Bound>(b);
    if (b.lo == v) return Bound::of(b.lo + b.stride, b.hi, b.stride);
    if (b.hi == v) return Bound::of(b.lo, b.hi - b.stride, b.stride);
    return b;
}

// Arithmetic on bounded values of the given width. `err` is set when the result
// may leave the representable range (or divide by zero); `b` is then meaningless.
struct Arith {
    Bound b;
    std::string err;
};

inline Arith arith(const std::string& op, const Bound& a, const Bound& b, int size) {
    u128 max = maxOf(size);
    std::string tooBig = "may exceed " + std::to_string(maxOf(size));
    if (op == "+") {
        u128 hi = (u128)a.hi + b.hi;
        if (hi > max) return {{}, tooBig};
        return {Bound::of(a.lo + b.lo, (uint64_t)hi, std::gcd(a.stride, b.stride)), ""};
    }
    if (op == "-") {
        if (a.lo < b.hi) return {{}, "may go below 0"};
        return {Bound::of(a.lo - b.hi, a.hi - b.lo, std::gcd(a.stride, b.stride)), ""};
    }
    if (op == "*") {
        u128 hi = (u128)a.hi * b.hi;
        if (hi > max) return {{}, tooBig};
        uint64_t stride;
        if (a.isSingle()) stride = a.lo * b.stride; // c * {lo, lo+s, ...} is exact
        else if (b.isSingle()) stride = b.lo * a.stride;
        else // a stride carries over only if all of that operand's values are multiples of it
            stride = (a.lo % a.stride == 0 ? a.stride : 1) * (b.lo % b.stride == 0 ? b.stride : 1);
        return {Bound::of(a.lo * b.lo, (uint64_t)hi, stride), ""};
    }
    if (op == "/" || op == "%") {
        if (b.lo == 0) return {{}, "may divide by 0"};
        if (op == "/") return {Bound::of(a.lo / b.hi, a.hi / b.lo, 1), ""};
        if (a.hi < b.lo) return {a, ""};
        return {Bound::of(0, std::min(a.hi, b.hi - 1), 1), ""};
    }
    return {{}, "unsupported operator"};
}
