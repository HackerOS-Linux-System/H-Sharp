#pragma once
#include "hsh_rt_decls.h"
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <tuple>
#include <functional>
#include <memory>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <chrono>
#include <type_traits>
#include <utility>
#include <new>

namespace hs {

// ───────────────────────────── diagnostics ──────────────────────────────────
[[noreturn]] inline void die(const char* kind, const char* what, const char* loc) {
    fprintf(stderr, "%s: %s (at %s)\n", kind, what, loc ? loc : "?");
    fflush(stdout);
    exit(1);
}
inline void warn(const char* what, const char* loc) {
#ifdef HSH_STRICT_MEMORY
    die("error", what, loc);
#else
    // One line per distinct (message, location) pair — loops would otherwise flood stderr.
    static const char* seen_what[64]; static const char* seen_loc[64]; static int n = 0;
    for (int i = 0; i < n; i++) if (seen_what[i] == what && seen_loc[i] == loc) return;
    if (n < 64) { seen_what[n] = what; seen_loc[n] = loc; n++; }
    fprintf(stderr, "warning: %s (at %s)\n", what, loc ? loc : "?");
#endif
}

// ───────────────────────────── core value types ─────────────────────────────
struct Nil {
    template<class T> operator T*() const { return nullptr; }
};
static constexpr Nil nil{};

struct Str {
    const char* p;
    Str() : p("") {}
    Str(const char* s) : p(s ? s : "") {}
    Str(Nil);
    Str(char* s) : p(s ? s : "") {}
    Str(const std::string& s) : p(strdup(s.c_str())) {}
    operator const char*() const { return p; }
    const char* c_str() const { return p; }
    int64_t size() const;
};
namespace hs {
// strlen with a tiny pointer cache: scanning a multi-megabyte source with `s.len()` / `byte_at(s, i)` in a
// loop would otherwise be O(n²).  Only long strings are cached and the entry is validated on every hit.
inline int64_t fast_strlen(const char* p) {
    const char* e = (const char*)memchr(p, 0, 256);
    if (e) return (int64_t)(e - p);
    struct Ent { const char* p; int64_t n; };
    static thread_local Ent cache[4]; static thread_local unsigned next = 0;
    for (auto& c : cache) if (c.p == p && p[c.n] == 0 && p[c.n > 0 ? c.n - 1 : 0] != 0) return c.n;
    int64_t n = (int64_t)strlen(p);
    cache[next++ & 3] = Ent{p, n};
    return n;
}
}
inline int64_t Str::size() const { return hs::fast_strlen(p); }
inline Str operator+(Str a, Str b) { return Str(hsh_strcat(a.p, b.p)); }
inline Str& operator+=(Str& a, Str b) { a = a + b; return a; }
struct Any;

struct Any {
    int64_t v;
    Any() : v(0) {}
    Any(int64_t x) : v(x) {}
    Any(int x) : v(x) {}
    Any(Nil) : v(0) {}
    Any(Str s) : v((int64_t)(intptr_t)s.p) {}
    Any(const char* s) : v((int64_t)(intptr_t)s) {}
    Any(double d) { memcpy(&v, &d, 8); }
    Any(bool b) : v(b) {}
    template<class T> Any(T* p) : v((int64_t)(intptr_t)p) {}
    template<class T, class = std::enable_if_t<!std::is_same_v<T, Any>>> operator T() const;
};

inline Str::Str(Nil) : p("") {}
#define HS_ANY_OP(OP) \
    template<class T, class = std::enable_if_t<std::is_arithmetic_v<T>>> inline auto operator OP(Any a, T b) { return a.v OP (int64_t)b; } \
    template<class T, class = std::enable_if_t<std::is_arithmetic_v<T>>> inline auto operator OP(T a, Any b) { return (int64_t)a OP b.v; } \
    inline auto operator OP(Any a, Any b) { return a.v OP b.v; }
HS_ANY_OP(|) HS_ANY_OP(&) HS_ANY_OP(^) HS_ANY_OP(<<) HS_ANY_OP(>>) HS_ANY_OP(+) HS_ANY_OP(-) HS_ANY_OP(*) HS_ANY_OP(/) HS_ANY_OP(%)
HS_ANY_OP(<) HS_ANY_OP(>) HS_ANY_OP(<=) HS_ANY_OP(>=)
inline Str operator+(Str a, Any b) { return a + Str((const char*)(intptr_t)b.v); }
inline Str operator+(Any a, Str b) { return Str((const char*)(intptr_t)a.v) + b; }
struct Range { int64_t a, b; bool incl; };
struct NoMatch { template<class T> operator T() const { __builtin_trap(); } };

template<class T> struct Arr;
template<class T> struct Opt;
template<class T> struct is_arr : std::false_type {};
template<class T> struct is_arr<Arr<T>> : std::true_type {};
template<class T> struct is_opt : std::false_type {};
template<class T> struct is_opt<Opt<T>> : std::true_type {};
template<class T> struct is_tuple : std::false_type {};
template<class... T> struct is_tuple<std::tuple<T...>> : std::true_type {};
template<class T> struct is_fn : std::false_type {};
template<class T> struct is_fn<std::function<T>> : std::true_type {};

struct EnumBase {};
struct StructBase {};

template<class T> inline int64_t pack(const T& x);
template<class T> inline T unpack(int64_t v);

template<class T> struct Opt {
    bool has = false;
    T v{};
    Opt() {}
    Opt(Nil) {}
    Opt(const T& x) : has(true), v(x) {}
    template<class U, class = std::enable_if_t<std::is_convertible_v<U, T> && !is_opt<std::decay_t<U>>::value && !std::is_same_v<std::decay_t<U>, Nil>>>
    Opt(const U& x) : has(true), v((T)x) {}
    explicit operator bool() const { return has; }
    // H# narrows `T?` to `T` after a nil check (`if x != nil then x ..`, `let y: T = x`, `f(x)`, `a = x`);
    // the backend has no static types, so the narrowing happens here.
    operator const T&() const { return v; }
};

// `if c then a else b`: the two branches may have different C++ types (`Str` vs `Any`, `T` vs `Opt<T>`), which makes a
// plain `?:` ambiguous or ill-formed. Branches are lazy (lambdas); the result gets a common type.
template<class T> struct tern_tag { using type = T; };
template<class A, class B> constexpr auto tern_pick() {
    using a = std::decay_t<A>; using b = std::decay_t<B>;
    if constexpr (std::is_same_v<a, b>) return tern_tag<a>{};
    else if constexpr (std::is_same_v<a, Any>) return tern_tag<b>{};
    else if constexpr (std::is_same_v<b, Any>) return tern_tag<a>{};
    // `Arr<Str>` vs `Arr<Any>` (e.g. `[]` hinted as `[string]` vs `string_split`): both convert to each other, so `?:` is
    // ambiguous - prefer the concretely typed array
    else if constexpr (is_arr<a>::value && is_arr<b>::value && std::is_convertible_v<a, b> && std::is_convertible_v<b, a>) {
        if constexpr (std::is_same_v<a, Arr<Any>>) return tern_tag<b>{}; else return tern_tag<a>{};
    }
    else if constexpr (is_opt<a>::value && !is_opt<b>::value && std::is_convertible_v<b, a>) return tern_tag<a>{};
    else if constexpr (is_opt<b>::value && !is_opt<a>::value && std::is_convertible_v<a, b>) return tern_tag<b>{};
    else return tern_tag<decltype(true ? std::declval<A>() : std::declval<B>())>{};
}
template<class F, class G> inline auto tern(bool c, F&& f, G&& g) {
    using A = decltype(f()); using B = decltype(g());
    if constexpr (std::is_void_v<A> && std::is_void_v<B>) { if (c) f(); else g(); }
    else {
        using R = typename decltype(tern_pick<A, B>())::type;
        if (c) return R(f()); else return R(g());
    }
}

// `match opt is nil => .. v => .. end`: a bare binding arm after a `nil` arm sees the unwrapped value.
// Non-optional subjects pass through unchanged.
template<class T> inline const T& unopt(const Opt<T>& o) { return o.v; }
template<class T> inline T& unopt(Opt<T>& o) { return o.v; }
template<class T> inline T&& unopt(T&& x) { return std::forward<T>(x); }

template<class T> struct Arr {
    HshArray* a;
    Arr() : a(nullptr) {}
    Arr(HshArray* p) : a(p) {}
    Arr(Nil) : a(nullptr) {}
    template<class U, class = std::enable_if_t<!std::is_same_v<U, T>>> Arr(const Arr<U>& o) : a(o.a) {}
    int64_t len() const { return a ? a->len : 0; }
};
struct EmptyArr { template<class T> operator Arr<T>() const { return Arr<T>(hsh_array_new()); } };
template<class T> inline Arr<T> wrap_arr(HshArray* a) { return Arr<T>(a); }
using Bytes = Arr<int64_t>;

template<class T> inline int64_t pack(const T& x) {
    if constexpr (std::is_same_v<T, Str>) return (int64_t)(intptr_t)x.p;
    else if constexpr (std::is_same_v<T, Any>) return x.v;
    else if constexpr (std::is_same_v<T, bool>) return x ? 1 : 0;
    else if constexpr (std::is_floating_point_v<T>) { double d = (double)x; int64_t r; memcpy(&r, &d, 8); return r; }
    else if constexpr (std::is_pointer_v<T>) return (int64_t)(intptr_t)x;
    else if constexpr (std::is_integral_v<T>) return (int64_t)x;
    else if constexpr (is_arr<T>::value) return (int64_t)(intptr_t)x.a;
    else if constexpr (std::is_same_v<T, Nil>) return 0;
    else { // Opt / tuple / std::function → boxed copy
        T* b = new (hsh_alloc_ex(sizeof(T))) T(x);
        return (int64_t)(intptr_t)b;
    }
}
template<class T> inline T unpack(int64_t v) {
    if constexpr (std::is_same_v<T, Str>) return Str((const char*)(intptr_t)v);
    else if constexpr (std::is_same_v<T, Any>) { Any a; a.v = v; return a; }
    else if constexpr (std::is_same_v<T, bool>) return v != 0;
    else if constexpr (std::is_floating_point_v<T>) { double d; memcpy(&d, &v, 8); return (T)d; }
    else if constexpr (std::is_pointer_v<T>) return (T)(intptr_t)v;
    else if constexpr (std::is_integral_v<T>) return (T)v;
    else if constexpr (is_arr<T>::value) return T((HshArray*)(intptr_t)v);
    else { if (!v) return T{}; return *(T*)(intptr_t)v; }
}
template<class T, class> Any::operator T() const { return unpack<T>(v); }

// ───────────────── generic conversion used by C-runtime call wrappers ───────
template<class To, class From> inline To cv(const From& f) {
    if constexpr (std::is_same_v<To, From>) return f;
    else if constexpr (std::is_same_v<To, void>) return;
    else if constexpr (std::is_same_v<To, Str>) {
        if constexpr (std::is_pointer_v<From>) return Str((const char*)f); else return Str((const char*)(intptr_t)pack(f));
    }
    else if constexpr (std::is_same_v<From, Str>) {
        if constexpr (std::is_pointer_v<To>) return (To)f.p; else return unpack<To>((int64_t)(intptr_t)f.p);
    }
    else if constexpr (std::is_pointer_v<To> && is_arr<From>::value) return (To)f.a;
    else if constexpr (is_arr<To>::value && std::is_pointer_v<From>) return To((HshArray*)f);
    else if constexpr (std::is_pointer_v<To> && std::is_pointer_v<From>) return (To)f;
    else if constexpr (std::is_arithmetic_v<To> && std::is_arithmetic_v<From>) return (To)f;
    else return unpack<To>(pack(f));
}
template<class R, class... P, class... A>
inline R ccall(R (*f)(P...), const A&... a) { return f(cv<P>(a)...); }
// Result of a C-runtime call, shaped like the declared H# type D (arrays keep their C shape).
template<class D, class C> inline auto fin(C c) {
    if constexpr (std::is_same_v<C, HshArray*>) return Arr<Any>(c);
    else if constexpr (std::is_same_v<D, void>) return;
    else return cv<D>(c);
}

inline Str wrap(const char* s); inline Str wrap(char* s); inline bool wrap(bool b);
inline Arr<Any> wrap(HshArray* a); inline Any wrap(void* p); template<class T> inline T wrap(T v);
template<class D, class F, class... A> inline auto call_fin(F f, const A&... a) {
    using C = decltype(ccall(f, a...));
    if constexpr (std::is_void_v<C>) { ccall(f, a...); if constexpr (std::is_void_v<D>) return; else return D{}; }
    else return fin<D>(ccall(f, a...));
}
template<class F, class... A> inline auto call_wrap(F f, const A&... a) {
    using C = decltype(ccall(f, a...));
    if constexpr (std::is_void_v<C>) { ccall(f, a...); return; } else return wrap(ccall(f, a...));
}

// ───────────────────────────── string conversion ────────────────────────────
inline Str tostr(Str s) { return s; }
inline Str tostr(const char* s) { return Str(s); }
inline Str tostr(bool b) { return Str(b ? "true" : "false"); }
inline Str tostr(double d) { return Str(hsh_float_to_string(d)); }
inline Str tostr(float d) { return Str(hsh_float_to_string((double)d)); }
inline Str tostr(Nil) { return Str("nil"); }
inline Str tostr(Any a) { return Str(hsh_int_to_string(a.v)); }
template<class T, class = std::enable_if_t<std::is_integral_v<T> && !std::is_same_v<T, bool>>>
inline Str tostr(T i) { return Str(hsh_int_to_string((int64_t)i)); }
template<class T> inline Str tostr(T* p) { return Str(hsh_int_to_string((int64_t)(intptr_t)p)); }
template<class T> inline Str tostr(const Arr<T>& a);
template<class T> inline Str tostr(const Opt<T>& o) { return o.has ? tostr(o.v) : Str("nil"); }
template<class T> inline Str tostr(const Arr<T>& a) {
    Str out("[");
    for (int64_t i = 0; i < a.len(); i++) { if (i) out = out + Str(", "); out = out + tostr(unpack<T>(a.a->data[i])); }
    return out + Str("]");
}
template<class... T> inline Str tostr(const std::tuple<T...>& t) {
    Str out("("); bool first = true;
    std::apply([&](const auto&... e) { ((out = out + Str(first ? "" : ", ") + tostr(e), first = false), ...); }, t);
    return out + Str(")");
}

// ───────────────────────────── equality / ordering ──────────────────────────
inline bool eq(Str a, Str b) { return strcmp(a.p, b.p) == 0; }
template<class A, class B> inline bool eq(const A& a, const B& b);
template<class T> inline bool eq(const Opt<T>& a, Nil) { return !a.has; }
template<class T> inline bool eq(Nil, const Opt<T>& a) { return !a.has; }
inline bool eq(Nil, Nil) { return true; }
template<class T> inline bool eq(const Arr<T>& a, Nil) { return a.a == nullptr; }
template<class T> inline bool eq(T* a, Nil) { return a == nullptr; }
template<class T> inline bool eq(Nil, T* a) { return a == nullptr; }
inline bool eq(Any a, Nil) { return a.v == 0; }
inline bool eq(Str a, Nil) { return a.p == nullptr || *a.p == 0 ? false : false; }
template<class T> inline bool eq(const Opt<T>& a, const Opt<T>& b) { return a.has == b.has && (!a.has || eq(a.v, b.v)); }
template<class A, class B> inline bool eq(const A& a, const B& b) {
    if constexpr (std::is_pointer_v<A> && std::is_pointer_v<B>) {
        using P = std::remove_pointer_t<A>;
        if constexpr (std::is_base_of_v<EnumBase, P>) { if (a == b) return true; if (!a || !b) return false; return a->eq_(b); }
        else return (const void*)a == (const void*)b;
    }
    else if constexpr (is_opt<A>::value && !is_opt<B>::value) return a.has && eq(a.v, b);
    else if constexpr (!is_opt<A>::value && is_opt<B>::value) return b.has && eq(a, b.v);
    else if constexpr (std::is_same_v<A, Str> || std::is_same_v<B, Str>) return eq(cv<Str>(a), cv<Str>(b));
    else if constexpr (std::is_same_v<A, Any> || std::is_same_v<B, Any>) return pack(a) == pack(b);
    else if constexpr (is_arr<A>::value && is_arr<B>::value) return a.a == b.a;
    else if constexpr (is_tuple<A>::value) return a == b;
    else return a == b;
}
template<class A, class B> inline bool ne(const A& a, const B& b) { return !eq(a, b); }
inline bool lt(Str a, Str b) { return strcmp(a.p, b.p) < 0; }
inline bool lt(Any a, Any b) { return a.v < b.v; }
template<class A, class B> inline bool lt(const A& a, const B& b) { if constexpr (std::is_same_v<A, Str>) return strcmp(a.p, cv<Str>(b).p) < 0; else return a < b; }
template<class A, class B> inline bool gt(const A& a, const B& b) { return lt(b, a); }
template<class A, class B> inline bool le(const A& a, const B& b) { return !lt(b, a); }
template<class A, class B> inline bool ge(const A& a, const B& b) { return !lt(a, b); }

// ───────────────────────────── checked arithmetic ───────────────────────────
template<class A, class B> inline auto div(A a, B b, const char* loc) {
    using R = std::common_type_t<A, B>;
    if constexpr (std::is_integral_v<R>) {
        if (b == 0) { warn("integer division by zero (result 0)", loc); return (R)0; }
        if (b == -1) return (R)(0 - (typename std::make_unsigned<R>::type)a);
        return (R)(a / b);
    } else return (R)(a / b);
}
template<class A, class B> inline auto mod(A a, B b, const char* loc) {
    using R = std::common_type_t<A, B>;
    if constexpr (std::is_integral_v<R>) {
        if (b == 0) { warn("integer modulo by zero (result 0)", loc); return (R)0; }
        if (b == -1) return (R)0;
        return (R)(a % b);
    } else return (R)std::fmod((double)a, (double)b);
}

// ───────────────────────────── allocation helpers ───────────────────────────
template<class T> inline T* mk() { void* p = hsh_alloc_ex(sizeof(T)); memset(p, 0, sizeof(T)); return new (p) T(); }

// null-safe access: warns and hands back a zeroed scratch object
template<class T> inline T* p(T* x, const char* loc) {
    if (x) return x;
    warn("member access through a null struct pointer (using zeroed scratch object)", loc);
    static thread_local T scratch; scratch = T(); return &scratch;
}
template<class T> inline T* p(const Opt<T*>& x, const char* loc) { return p(x.has ? x.v : (T*)nullptr, loc); }

// `x.len` / `x.length` written as a field: a real field of a struct wins, otherwise the builtin length.
template<class T, class = void> struct has_len_field : std::false_type {};
template<class T> struct has_len_field<T, std::void_t<decltype(std::declval<T>().len)>> : std::true_type {};
template<class T> inline int64_t field_len(const T& x, const char* loc);
inline int64_t len(Str s);
// bounds already validated by the caller → no second strlen over the whole source
inline Str substr_unchecked(Str s, int64_t a, int64_t b) {
    if (a >= b) return Str("");
    size_t n = (size_t)(b - a);
    char* o = (char*)malloc(n + 1);
    memcpy(o, s.p + a, n); o[n] = 0;
    return Str(o);
}
// ───────────────────────────── arrays ───────────────────────────────────────
template<class T> inline int64_t len(const Arr<T>& a) { return a.len(); }
inline int64_t len(Str s) { return s.size(); }
template<class T> inline int64_t field_len(const T& x, const char* loc) {
    if constexpr (std::is_pointer_v<T>) {
        using P = std::remove_pointer_t<T>;
        if constexpr (has_len_field<P>::value) return (int64_t)p(x, loc)->len; else return len(x);
    } else return len(x);
}
template<class T> inline T idx(const Arr<T>& a, int64_t i, const char* loc) {
    if (!a.a || i < 0 || i >= a.a->len) { warn("array index out of bounds (read yields zero value)", loc); return T{}; }
    return unpack<T>(a.a->data[i]);
}
inline Str idx(Str s, int64_t i, const char* loc) {
    int64_t n = s.size();
    if (i < 0 || i >= n) { warn("string index out of bounds (read yields \"\")", loc); return Str(""); }
    return substr_unchecked(s, i, i + 1);
}
inline Str idx(Str s, Range r, const char* loc) {
    int64_t n = s.size(), a = r.a, b = r.incl ? r.b + 1 : r.b;
    if (a < 0 || b > n || a > b) { warn("string slice out of bounds (clamped)", loc); if (a < 0) a = 0; if (b > n) b = n; if (a > b) a = b; }
    return substr_unchecked(s, a, b);
}
template<class T> inline Arr<T> idx(const Arr<T>& s, Range r, const char* loc) {
    int64_t n = s.len(), a = r.a, b = r.incl ? r.b + 1 : r.b;
    if (a < 0 || b > n || a > b) { warn("array slice out of bounds (clamped)", loc); if (a < 0) a = 0; if (b > n) b = n; if (a > b) a = b; }
    return Arr<T>(hsh_array_slice(s.a, a, b));
}
template<class T, class V> inline void aset(const Arr<T>& a, int64_t i, const V& v, const char* loc) {
    if (!a.a || i < 0 || i >= a.a->len) { warn("array index out of bounds (write dropped)", loc); return; }
    a.a->data[i] = pack<T>((T)v);
}
template<class T, class V> inline void m_push_impl(Arr<T>& a, const V& v) {
    if (!a.a) a.a = hsh_array_new();
    if constexpr (is_opt<V>::value && !is_opt<T>::value) {   // pushing `T?` into `[T]`: nil → zero slot
        a.a = hsh_array_push(a.a, v.has ? pack<T>(v.v) : (int64_t)0);
    } else a.a = hsh_array_push(a.a, pack<T>(cv<T>(v)));
}
template<class T> inline Arr<T> concat(const Arr<T>& a, const Arr<T>& b) { return Arr<T>(hsh_array_concat(a.a, b.a)); }
template<class T> inline Arr<T> operator+(const Arr<T>& a, const Arr<T>& b) { return concat(a, b); }
template<class T> inline bool arr_contains(const Arr<T>& a, const T& v) {
    for (int64_t i = 0; i < a.len(); i++) if (eq(unpack<T>(a.a->data[i]), v)) return true;
    return false;
}
template<class... T> inline auto arr_lit(const char* /*loc*/, T... xs) {
    using E = std::common_type_t<T...>;
    Arr<E> r; r.a = hsh_array_new();
    ((r.a = hsh_array_push(r.a, pack<E>((E)xs))), ...);
    return r;
}
template<class E, class... T> inline Arr<E> arr_lit_t(T... xs) {
    Arr<E> r; r.a = hsh_array_new();
    ((r.a = hsh_array_push(r.a, pack<E>((E)xs))), ...);
    return r;
}

// ─────────────── tuples: `.0` / `.1` access and construction ────────────────
template<size_t N, class T> inline decltype(auto) tget(T&& t) { return std::get<N>(std::forward<T>(t)); }
template<size_t N, class T> inline auto tget(const Opt<T>& t) { return std::get<N>(t.v); }
template<class... T> inline auto tup(T... xs) { return std::make_tuple(xs...); }

// ───────────────────────────── try (`?`) support ────────────────────────────
// `expr?`: nil / 0 → early-return the "zero" of the enclosing function's return type.
template<class T, class = void> struct has_try_ret : std::false_type {};
template<class T> struct has_try_ret<T*, std::void_t<decltype(std::declval<T>().try_fail_())>> : std::true_type {};
template<class T> inline bool try_fail(const Opt<T>& o) { return !o.has; }
template<class T, class = std::enable_if_t<has_try_ret<T*>::value>> inline bool try_fail(T* p) { return p->try_fail_(); }
template<class T> inline bool try_fail(const T& v) {
    if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) return v == 0;
    else if constexpr (std::is_pointer_v<T>) return v == nullptr;
    else if constexpr (std::is_same_v<T, Any>) return v.v == 0;
    else if constexpr (is_arr<T>::value) return v.a == nullptr;
    else return false;
}
template<class T> inline auto try_val(const Opt<T>& o) { return o.v; }
template<class T, class = std::enable_if_t<has_try_ret<T*>::value>> inline auto try_val(T* p) { return p->try_val_(); }
template<class T> inline const T& try_val(const T& v) { return v; }
template<class R> inline R try_ret();
template<class R, class T> inline R try_ret_for(const T& v) {
    if constexpr (std::is_pointer_v<T> && has_try_ret<T>::value) return v->template try_ret_<R>();
    else return try_ret<R>();
}
template<class R> inline R try_ret() { if constexpr (std::is_void_v<R>) return; else return R{}; }

// ───────────────────────────── async tasks ──────────────────────────────────
template<class T> struct Task { void* h; };
template<class T> inline void* task_thunk(void* p) {
    auto* f = (std::function<int64_t()>*)p;
    int64_t r = (*f)();
    delete f;
    return (void*)(intptr_t)r;
}
template<class T, class F> inline Task<T> spawn(F f) {
    auto* fn = new std::function<int64_t()>([f]() mutable -> int64_t {
        if constexpr (std::is_void_v<T>) { f(); return 0; } else return pack<T>(f());
    });
    return Task<T>{ hsh_task_spawn((void*)&task_thunk<T>, fn) };
}
template<class T> inline T await_(Task<T> t) {
    int64_t r = hsh_task_wait(t.h);
    if constexpr (std::is_void_v<T>) return; else return unpack<T>(r);
}
template<class T> inline T await_(T v) { return v; }   // `await` on a non-async value is the identity

// ───────────────────────────── generic enum constructor proxy ───────────────
template<template<class...> class E, int Tag, class... Args> struct EnumProxy {
    std::tuple<Args...> a;
    template<class... X> operator E<X...>*() const { auto* r = mk<E<X...>>(); r->tag = Tag; r->set_(a); return r; }
};
template<template<class...> class E, int Tag, class... Args>
inline EnumProxy<E, Tag, std::decay_t<Args>...> enum_proxy(Args&&... a) { return {std::make_tuple(a...)}; }

// ───────────────────────────── C-return-value normalisation ─────────────────
inline Str wrap(const char* s) { return Str(s); }
inline Str wrap(char* s) { return Str(s); }
inline bool wrap(bool b) { return b; }
template<class T> inline T wrap(T v) {
    if constexpr (std::is_same_v<T, HshArray*>) return v;
    else return v;
}
inline Arr<Any> wrap(HshArray* a) { return Arr<Any>(a); }
inline Any wrap(void* p) { return Any(p); }

// ───────────────────────────── closures / function values ───────────────────
template<class T> using Fn = std::function<T>;

// ───────────────────────────── arena RAII (`@arena`, `unsafe arena`) ─────────
struct ArenaScope {
    HshArena* a;
    ArenaScope(int64_t kind, uint64_t cap) { a = hsh_arena_new_kind(cap, kind); hsh_arena_push_current(a); }
    ~ArenaScope() { hsh_arena_pop_current(); hsh_arena_free(a); }
    ArenaScope(const ArenaScope&) = delete; ArenaScope& operator=(const ArenaScope&) = delete;
};
// Values leaving an @arena function must outlive the arena: strings are copied
// to the malloc heap; anything else is returned as-is (and a warning is issued
// by the compiler's static audit when it can tell it points into the arena).
inline Str arena_escape(Str s) { return Str(strdup(s.p)); }
template<class T> inline T arena_escape(T v) { return v; }

// ───────────────────────────── @safety scope-end drop ────────────────────────
// Frees an owned array local when its scope ends (the compiler only emits this for arrays that provably never escape).
template<class T> struct DropArr {
    Arr<T>& r;
    explicit DropArr(Arr<T>& x) : r(x) {}
    ~DropArr() { if (r.a) { hsh_array_drop(r.a); r.a = nullptr; } }
    DropArr(const DropArr&) = delete; DropArr& operator=(const DropArr&) = delete;
};

// ───────────────────────────── @arc RAII ─────────────────────────────────────
struct ArcGuard {
    void* p; bool armed = true;
    explicit ArcGuard(void* ptr) : p(ptr) {}
    ~ArcGuard() { if (armed && p) hsh_rc_release(p); }
    void disarm() { armed = false; }
    ArcGuard(const ArcGuard&) = delete; ArcGuard& operator=(const ArcGuard&) = delete;
};

// ───────────────────────────── test harness ──────────────────────────────────
struct TestState { int run = 0, failed = 0, skipped = 0; bool cur_failed = false; const char* cur = ""; };
inline TestState& tstate() { static TestState s; return s; }
inline void tfail(const char* msg) {
    TestState& t = tstate(); t.cur_failed = true;
    fprintf(stderr, "    assertion failed in %s: %s\n", t.cur, msg);
}

} // namespace hs

using hs::Str; using hs::Any; using hs::Arr; using hs::Opt; using hs::Bytes;

// ═════════════════════════════════════════════════════════════════════════════
// Builtin functions (called from generated code as `hs_b_<name>`)
// Hand-written ones live here; thin wrappers around the C runtime for the
// remaining names are generated per program from the builtin registry.
// ═════════════════════════════════════════════════════════════════════════════
inline void hs_b_write(Str s)   { hsh_println(s.p); }
inline void hs_b_writeln(Str s) { hsh_println(s.p); }
inline void hs_b_println(Str s) { hsh_println(s.p); }
inline void hs_b_print(Str s)   { hsh_print(s.p); }
// edition 2027: `ewrite(x)` = `write(x)` on stderr (newline-terminated; stdout is flushed first so interleaving stays readable)
inline void hs_b_ewrite(Str s)  { fflush(stdout); fputs(s.p ? s.p : "", stderr); fputc('\n', stderr); }
// edition 2027: `defer <stmt>` is desugared by the parser to `let __defer_N = defer_guard(|| is <stmt> end)`.
// The guard runs its closure when the enclosing C++ scope ends (fall-through, return, break, continue, exception) in
// reverse order of declaration. Move-only so the closure runs exactly once.
struct DeferGuard {
    std::function<void()> fn;
    explicit DeferGuard(std::function<void()> f) : fn(std::move(f)) {}
    DeferGuard(DeferGuard&& o) noexcept : fn(std::move(o.fn)) { o.fn = nullptr; }
    DeferGuard(const DeferGuard&) = delete;
    DeferGuard& operator=(const DeferGuard&) = delete;
    DeferGuard& operator=(DeferGuard&&) = delete;
    ~DeferGuard() { if (fn) fn(); }
};
template<class F> inline DeferGuard hs_b_defer_guard(F f) { return DeferGuard(std::function<void()>(std::move(f))); }
// edition 2027: `errdefer <stmt>` runs only when the function leaves through a `return` that carries an error
// (`err` != "" or the last element of a `(T, err)` tuple != ""). Generated functions that contain an `errdefer` keep a
// local `__hs_err_exit` flag that each `return` sets from the value it returns; the guard holds a pointer to it.
namespace hs {
inline bool is_err_exit(const Str& s) { return s.p && s.p[0]; }
template<class... T> inline bool is_err_exit(const std::tuple<T...>& t) { return is_err_exit(std::get<sizeof...(T) - 1>(t)); }
template<class T> inline bool is_err_exit(const T&) { return false; }
}
struct ErrDeferGuard {
    const bool* flag; std::function<void()> fn;
    ErrDeferGuard(const bool* f, std::function<void()> g) : flag(f), fn(std::move(g)) {}
    ErrDeferGuard(ErrDeferGuard&& o) noexcept : flag(o.flag), fn(std::move(o.fn)) { o.fn = nullptr; }
    ErrDeferGuard(const ErrDeferGuard&) = delete;
    ErrDeferGuard& operator=(const ErrDeferGuard&) = delete;
    ErrDeferGuard& operator=(ErrDeferGuard&&) = delete;
    ~ErrDeferGuard() { if (fn && flag && *flag) fn(); }
};
template<class F> inline ErrDeferGuard hs_b_errdefer_guard(const bool* flag, F f) { return ErrDeferGuard(flag, std::function<void()>(std::move(f))); }
template<class T> inline Str hs_b_to_string(const T& v) { return hs::tostr(v); }
inline Str hs_b_to_string() { return Str("0"); }
template<class T> inline int64_t hs_b_len(const T& v) { return hs::len(v); }
[[noreturn]] inline void hs_b_panic(Str m) { hsh_panic(m.p); __builtin_unreachable(); }
[[noreturn]] inline void hs_b_exit(int64_t c = 0) { fflush(stdout); exit((int)c); }
inline int64_t hs_b_to_int(Str s) { return hsh_atoll(s.p); }
inline int64_t hs_b_to_int(double d) { return (int64_t)d; }
inline int64_t hs_b_to_int(int64_t d) { return d; }
inline double  hs_b_to_float(Str s) { return hsh_atof(s.p); }
inline double  hs_b_to_float(int64_t i) { return (double)i; }
inline double  hs_b_to_float(double i) { return i; }
inline Str     hs_b_to_hex(int64_t v) { char* b = (char*)hsh_alloc_ex(32); snprintf(b, 32, "%llx", (unsigned long long)v); return Str(b); }
inline int64_t hs_b_to_int_from_hex(Str s) { return (int64_t)strtoll(s.p, nullptr, 16); }

// math -----------------------------------------------------------------------
inline double hs_b_sin(double x) { return std::sin(x); }
inline double hs_b_cos(double x) { return std::cos(x); }
inline double hs_b_tan(double x) { return std::tan(x); }
inline double hs_b_sqrt(double x) { return std::sqrt(x); }
inline double hs_b_floor(double x) { return std::floor(x); }
inline double hs_b_ceil(double x) { return std::ceil(x); }
inline double hs_b_pow(double a, double b) { return std::pow(a, b); }
inline double hs_b_abs(double x) { return std::fabs(x); }
inline int64_t hs_b_abs(int64_t x) { return x < 0 ? -x : x; }
inline int64_t hs_b_min(int64_t a, int64_t b) { return a < b ? a : b; }
inline int64_t hs_b_max(int64_t a, int64_t b) { return a > b ? a : b; }
inline double hs_b_min(double a, double b) { return a < b ? a : b; }
inline double hs_b_max(double a, double b) { return a > b ? a : b; }

// strings --------------------------------------------------------------------
inline int64_t hs_b_string_len(Str s) { return s.size(); }
inline Str hs_b_string_at(Str s, int64_t i) { return hs::idx(s, i, "string_at"); }
inline Str hs_b_string_slice(Str s, int64_t a, int64_t b) { return hs::idx(s, hs::Range{a, b, false}, "string_slice"); }
inline bool hs_b_starts_with(Str s, Str p) { return strncmp(s.p, p.p, strlen(p.p)) == 0; }
inline bool hs_b_ends_with(Str s, Str p) { size_t a = strlen(s.p), b = strlen(p.p); return b <= a && strcmp(s.p + a - b, p.p) == 0; }
inline bool hs_b_contains(Str s, Str p) { return strstr(s.p, p.p) != nullptr; }
inline int64_t hs_b_string_find(Str s, Str p) { const char* r = strstr(s.p, p.p); return r ? (int64_t)(r - s.p) : -1; }
inline int64_t hs_b_string_rfind(Str s, Str p) {
    size_t n = strlen(p.p); int64_t best = -1; const char* c = s.p;
    while ((c = strstr(c, p.p))) { best = (int64_t)(c - s.p); c += (n ? 1 : 1); if (!*c && !n) break; }
    return best;
}
inline Str hs_b_string_repeat(Str s, int64_t n) { Str o(""); for (int64_t i = 0; i < n; i++) o = o + s; return o; }
inline Str hs_b_string_pad_right(Str s, int64_t w) { Str o = s; while (o.size() < w) o = o + Str(" "); return o; }
inline Str hs_b_string_trim_right(Str s) { int64_t n = s.size(); while (n > 0 && isspace((unsigned char)s.p[n - 1])) n--; return Str(hsh_substr(s.p, 0, n)); }

// arrays ---------------------------------------------------------------------
template<class T, class V> inline Arr<T> hs_b_array_push(Arr<T> a, V v) { hs::m_push_impl(a, v); return a; }
template<class T> inline int64_t hs_b_array_len(const Arr<T>& a) { return a.len(); }
template<class T> inline int64_t hs_b_array_count(const Arr<T>& a) { return a.len(); }
template<class T> inline T hs_b_array_get(const Arr<T>& a, int64_t i) { return hs::idx(a, i, "array_get"); }
template<class T, class V> inline Arr<T> hs_b_array_set(Arr<T> a, int64_t i, V v) { hs::aset(a, i, v, "array_set"); return a; }
template<class T, class V> inline bool hs_b_array_contains(const Arr<T>& a, const V& v) { return hs::arr_contains(a, (T)v); }
template<class T> inline Arr<T> hs_b_array_concat(const Arr<T>& a, const Arr<T>& b) { return hs::concat(a, b); }
template<class T> inline Arr<T> hs_b_array_new(T*) { return Arr<T>(hsh_array_new()); }

// raw pointers / arc / arena -------------------------------------------------
inline Any hs_b_arc_alloc(int64_t n) { return Any(hsh_rc_alloc((uint64_t)n)); }
inline void hs_b_arc_retain(Any p) { hsh_rc_retain((void*)(intptr_t)p.v); }
inline void hs_b_arc_release(Any p) { hsh_rc_release((void*)(intptr_t)p.v); }
inline int64_t hs_b_arc_count(Any p) { return hsh_rc_count((void*)(intptr_t)p.v); }
#define HS_PTR_RW(NAME, CT, HT) \
    inline HT hs_b_ptr_read_##NAME(Any p, int64_t off) { CT v; memcpy(&v, (char*)(intptr_t)p.v + off, sizeof(CT)); return (HT)v; } \
    inline void hs_b_ptr_write_##NAME(Any p, int64_t off, HT x) { CT v = (CT)x; memcpy((char*)(intptr_t)p.v + off, &v, sizeof(CT)); }
HS_PTR_RW(i64, int64_t, int64_t) HS_PTR_RW(i32, int32_t, int64_t) HS_PTR_RW(i16, int16_t, int64_t)
HS_PTR_RW(i8, int8_t, int64_t)   HS_PTR_RW(f64, double, double)   HS_PTR_RW(f32, float, double)
inline Any  hs_b_ptr_read_ptr(Any p, int64_t off) { int64_t v; memcpy(&v, (char*)(intptr_t)p.v + off, 8); Any a; a.v = v; return a; }
inline void hs_b_ptr_write_ptr(Any p, int64_t off, Any x) { memcpy((char*)(intptr_t)p.v + off, &x.v, 8); }
inline bool hs_b_ptr_is_null(Any p) { return p.v == 0; }
inline Any  hs_b_ptr_add(Any p, int64_t off) { Any a; a.v = p.v + off; return a; }
inline int64_t hs_b_arena_checkpoint() { return hsh_arena_checkpoint(); }
inline void hs_b_arena_rewind(int64_t m) { hsh_arena_rewind(m); }
inline int64_t hs_b_arena_used() { return hsh_arena_used(); }
inline int64_t hs_b_arena_capacity() { return hsh_arena_capacity(); }

// process / env --------------------------------------------------------------
inline Arr<Str> hs_b_env_args() {
    Arr<Str> r; r.a = hsh_array_new();
    for (int i = 0; i < _hsh_argc; i++) r.a = hsh_array_push(r.a, hs::pack(Str(_hsh_argv[i])));
    return r;
}

// assertions (used by `h# test`; harmless in normal builds) ---------------------
template<class A, class B> inline void hs_b_assert_eq(const A& a, const B& b) {
    if (!hs::eq(a, b)) hs::tfail((std::string("assert_eq: left=") + hs::tostr(a).p + " right=" + hs::tostr(b).p).c_str());
}
template<class A, class B> inline void hs_b_assert_ne(const A& a, const B& b) {
    if (hs::eq(a, b)) hs::tfail((std::string("assert_ne: both=") + hs::tostr(a).p).c_str());
}
inline void hs_b_assert_true(bool b)  { if (!b) hs::tfail("assert_true"); }
inline void hs_b_assert_false(bool b) { if (b) hs::tfail("assert_false"); }
template<class T> inline void hs_b_assert_nil(const T& v) { if (!hs::eq(v, hs::nil)) hs::tfail("assert_nil"); }
template<class T> inline void hs_b_assert_not_nil(const T& v) { if (hs::eq(v, hs::nil)) hs::tfail("assert_not_nil"); }
inline void hs_b_assert_approx(double a, double b, double eps) { if (std::fabs(a - b) > eps) hs::tfail("assert_approx"); }
inline void hs_b_assert_contains(Str h, Str n) { if (!hs_b_contains(h, n)) hs::tfail("assert_contains"); }
inline void hs_b_assert_starts_with(Str h, Str n) { if (!hs_b_starts_with(h, n)) hs::tfail("assert_starts_with"); }
template<class T> inline void hs_b_assert_len(const Arr<T>& a, int64_t n) { if (a.len() != n) hs::tfail("assert_len"); }
inline void hs_b_fail(Str m) { hs::tfail(m.p); }
inline void hs_b_skip(Str why = Str()) { hs::tstate().skipped++; if (*why.p) fprintf(stderr, "    skipped %s: %s\n", hs::tstate().cur, why.p); }

// ── method-call dispatch (`x.name(args)` → hs_m_name(x, args)) ────────────────
// Built-in receivers; user `impl` methods add overloads in the generated unit.
template<class T> inline int64_t hs_m_len(const Arr<T>& a) { return a.len(); }
inline int64_t hs_m_len(Str s) { return s.size(); }
// an untyped local (`let w = words[i]`) is hs::Any; without this exact match `w.len()` is ambiguous as soon as a
// program has any other hs_m_len overload (T*, StringBuilder ...). Any holding a string is by far the common case.
inline int64_t hs_m_len(const Any& a) { return Str((const char*)(intptr_t)a.v).size(); }
template<class T> inline int64_t hs_m_length(const Arr<T>& a) { return a.len(); }
inline int64_t hs_m_length(Str s) { return s.size(); }
inline int64_t hs_m_length(const Any& a) { return Str((const char*)(intptr_t)a.v).size(); }
template<class T> inline int64_t hs_m_count(const Arr<T>& a) { return a.len(); }
template<class T, class V> inline void hs_m_push(Arr<T>& a, const V& v) { hs::m_push_impl(a, v); }
template<class T, class V> inline void hs_m_append(Arr<T>& a, const V& v) { hs::m_push_impl(a, v); }
template<class T> inline T hs_m_pop(Arr<T>& a) {
    if (!a.a || a.a->len == 0) { hs::warn("pop() on an empty array (yields zero value)", "pop"); return T{}; }
    T v = hs::unpack<T>(a.a->data[a.a->len - 1]); a.a->len--; return v;
}
template<class T, class V> inline bool hs_m_contains(const Arr<T>& a, const V& v) { return hs::arr_contains(a, (T)v); }
inline bool hs_m_contains(Str s, Str p) { return hs_b_contains(s, p); }
template<class T> inline T hs_m_get(const Arr<T>& a, int64_t i) { return hs::idx(a, i, "get"); }
template<class T> inline void hs_m_remove(Arr<T>& a, int64_t i) { if (a.a) hsh_array_remove(a.a, i); }
inline bool hs_m_starts_with(Str s, Str p) { return hs_b_starts_with(s, p); }
inline bool hs_m_ends_with(Str s, Str p) { return hs_b_ends_with(s, p); }
inline int64_t hs_m_index_of(Str s, Str p) { return hs_b_string_find(s, p); }
inline int64_t hs_m_parse_int(Str s) { return hsh_atoll(s.p); }
inline double hs_m_round(double d) { return std::round(d); }
inline double hs_m_floor(double d) { return std::floor(d); }
inline double hs_m_ceil(double d) { return std::ceil(d); }
inline double hs_m_sqrt(double d) { return std::sqrt(d); }
inline double hs_m_abs(double d) { return std::fabs(d); }
inline int64_t hs_m_abs(int64_t d) { return d < 0 ? -d : d; }

// ── aliases & extra hand-written builtins ───────────────────────────────────
#define HS_ALIAS(NEW, OLD) template<class... A> inline auto hs_b_##NEW(A&&... a) -> decltype(hs_b_##OLD(std::forward<A>(a)...)) { return hs_b_##OLD(std::forward<A>(a)...); }
HS_ALIAS(math_sqrt, sqrt) HS_ALIAS(math_floor, floor) HS_ALIAS(math_ceil, ceil) HS_ALIAS(math_sin, sin)
HS_ALIAS(math_cos, cos) HS_ALIAS(math_tan, tan) HS_ALIAS(math_pow, pow) HS_ALIAS(math_abs, abs)
HS_ALIAS(math_min, min) HS_ALIAS(math_max, max)
inline Str hs_b_str_join(Arr<Str> a, Str sep) { return Str(hsh_array_join(a.a, sep.p)); }
inline Str hs_b_env_home() { return Str(hsh_env_home()); }
inline Arr<Str> hs_b_string_chars(Str s) { Arr<Str> r; r.a = hsh_array_new(); for (int64_t i = 0; i < s.size(); i++) r.a = hsh_array_push(r.a, hs::pack(hs::idx(s, i, "chars"))); return r; }
inline Str hs_b_string_trim_start(Str s) { while (*s.p && isspace((unsigned char)*s.p)) s.p++; return s; }
inline Str hs_b_string_replace(Str s, Str from, Str to) { return Str(hsh_str_replace(s.p, from.p, to.p)); }
inline Str hs_b_string_replace_all(Str s, Str from, Str to) { return Str(hsh_str_replace(s.p, from.p, to.p)); }
inline Str hs_b_exec(Str c) { return Str(hsh_exec1(c.p)); }
inline Str hs_b_exec(Str c, Str a) { return Str(hsh_exec2(c.p, a.p)); }
inline Str hs_b_exec(Str c, Str a, Str b) { return Str(hsh_exec3(c.p, a.p, b.p)); }
inline Str hs_b_exec(Str c, Str a, Str b, Str d) { return Str(hsh_exec4(c.p, a.p, b.p, d.p)); }
inline Str hs_b_db_query_bind(Str db, Str sql, Str b1) { return Str(hsh_sqlite_query_bind1(db.p, sql.p, b1.p)); }
inline Str hs_b_db_query_bind(Str db, Str sql, Str b1, Str b2) { return Str(hsh_sqlite_query_bind2(db.p, sql.p, b1.p, b2.p)); }
inline Str hs_b_db_query_bind(Str db, Str sql, Str b1, Str b2, Str b3) { return Str(hsh_sqlite_query_bind3(db.p, sql.p, b1.p, b2.p, b3.p)); }
template<class T> inline T hs_b_array_pop(Arr<T>& a) { return hs_m_pop(a); }
inline hs::Opt<int64_t> hs_b_parse_int(Str s) {
    char* end = nullptr; const char* p = s.p; if (!*p) return hs::nil;
    long long v = strtoll(p, &end, 10); if (*end) return hs::nil; return (int64_t)v;
}
inline Arr<int64_t> hs_b_sort_ints(Arr<int64_t> a) { return Arr<int64_t>(hsh_sort_ints(a.a)); }
// comparator trampolines for sort_by / sort_by_key (C runtime wants a plain function pointer)
namespace hs { inline std::function<int64_t(int64_t, int64_t)>*& cmp_slot() { static thread_local std::function<int64_t(int64_t, int64_t)>* f = nullptr; return f; }
               inline int64_t cmp_tramp(int64_t a, int64_t b) { return (*cmp_slot())(a, b); } }
template<class T, class F> inline Arr<T> hs_b_sort_by(Arr<T> a, F f) {
    std::function<int64_t(int64_t, int64_t)> w = [&](int64_t x, int64_t y) -> int64_t { return (int64_t)f(hs::unpack<T>(x), hs::unpack<T>(y)); };
    auto* saved = hs::cmp_slot(); hs::cmp_slot() = &w;
    Arr<T> r(hsh_sort_by(a.a, &hs::cmp_tramp)); hs::cmp_slot() = saved; return r;
}
template<class T, class F> inline Arr<T> hs_b_sort_by_key(Arr<T> a, F f) {
    std::function<int64_t(int64_t, int64_t)> w = [&](int64_t x, int64_t y) -> int64_t { auto kx = f(hs::unpack<T>(x)), ky = f(hs::unpack<T>(y)); return hs::lt(kx, ky) ? -1 : (hs::lt(ky, kx) ? 1 : 0); };
    auto* saved = hs::cmp_slot(); hs::cmp_slot() = &w;
    Arr<T> r(hsh_sort_by(a.a, &hs::cmp_tramp)); hs::cmp_slot() = saved; return r;
}

// `std/sort.h#` calls `__builtin_sort_by(arr, cmp)` / `__builtin_sort_by_key(arr, key)`. The generic registry wrapper turned the
// std::function into a "function pointer" by boxing it on the heap (hs::cv -> unpack<fnptr>(pack(f))) and the C sorter then jumped into
// that heap object (SIGSEGV). Both go through the trampolines instead.
template<class T, class F> inline Arr<T> hs_b___builtin_sort_by(Arr<T> a, F f) { return hs_b_sort_by(a, f); }
// keys compared as strings when both look like pointers, as signed ints otherwise (same rule as hsh_sort_by_key); stable
template<class T, class F> inline Arr<T> hs_b___builtin_sort_by_key(Arr<T> a, F f) {
    if (!a.a) return Arr<T>(hsh_array_new());
    int64_t n = a.a->len;
    if (n < 2) return a;
    int64_t* keys = (int64_t*)malloc((size_t)n * sizeof(int64_t));
    int64_t* idx  = (int64_t*)malloc((size_t)n * sizeof(int64_t));
    int64_t* out  = (int64_t*)malloc((size_t)n * sizeof(int64_t));
    if (!keys || !idx || !out) { free(keys); free(idx); free(out); return a; }
    auto looks_ptr = [](int64_t v) { return (uint64_t)v > 0x10000ULL && (uint64_t)v < 0x7ffffffffffeULL; };
    for (int64_t i = 0; i < n; i++) { keys[i] = hs::pack(f(hs::unpack<T>(a.a->data[i]))); idx[i] = i; }
    for (int64_t i = 1; i < n; i++) {
        int64_t cur = idx[i], j = i;
        while (j > 0) {
            int64_t k1 = keys[idx[j-1]], k2 = keys[cur];
            bool gt = (looks_ptr(k1) && looks_ptr(k2)) ? (strcmp((const char*)(uintptr_t)k1, (const char*)(uintptr_t)k2) > 0) : (k1 > k2);
            if (!gt) break;
            idx[j] = idx[j-1]; j--;
        }
        idx[j] = cur;
    }
    for (int64_t i = 0; i < n; i++) out[i] = a.a->data[idx[i]];
    memcpy(a.a->data, out, (size_t)n * sizeof(int64_t));
    free(keys); free(idx); free(out);
    return a;
}

// ── C++-implemented builtins that never had a C symbol ────────────────────────
inline Str hs_b_string_upper(Str s) { return Str(hsh_to_upper(s.p)); }
inline Str hs_b_string_lower(Str s) { return Str(hsh_to_lower(s.p)); }
inline Bytes hs_b_string_to_bytes(Str s) {
    Bytes r; r.a = hsh_array_new();
    for (const unsigned char* c = (const unsigned char*)s.p; *c; ++c) r.a = hsh_array_push(r.a, (int64_t)*c);
    return r;
}
template<class T> inline void hs_b_array_remove(Arr<T>& a, int64_t i) { hs_m_remove(a, i); }
inline void hs_b_assert(bool c, Str msg = Str("assertion failed")) { if (!c) hsh_panic(msg.p); }
inline double hs_b_math_pi() { return 3.14159265358979323846; }
inline double hs_b_math_e() { return 2.71828182845904523536; }
inline double hs_b_math_tau() { return 6.28318530717958647692; }
inline double hs_b_math_fabs(double x) { return std::fabs(x); }
inline double hs_b_math_fmin(double a, double b) { return a < b ? a : b; }
inline double hs_b_math_fmax(double a, double b) { return a > b ? a : b; }
inline int64_t hs_b_min_int(int64_t a, int64_t b) { return a < b ? a : b; }
inline int64_t hs_b_max_int(int64_t a, int64_t b) { return a > b ? a : b; }
inline int64_t hs_b_math_clamp(int64_t v, int64_t lo, int64_t hi) { return v < lo ? lo : (v > hi ? hi : v); }
inline double hs_b_math_fclamp(double v, double lo, double hi) { return v < lo ? lo : (v > hi ? hi : v); }
inline int64_t hs_b_math_gcd(int64_t a, int64_t b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { int64_t t = a % b; a = b; b = t; } return a; }
inline int64_t hs_b_math_lcm(int64_t a, int64_t b) { if (!a || !b) return 0; int64_t g = hs_b_math_gcd(a, b); int64_t r = a / g * b; return r < 0 ? -r : r; }
inline int64_t hs_b_math_ipow(int64_t b, int64_t e) { int64_t r = 1; if (e < 0) return 0; while (e) { if (e & 1) r *= b; b *= b; e >>= 1; } return r; }

// ── tcp / atomics / base64url / string helpers (C++ implementations; no C symbol existed) ─────────
#if !defined(_WIN32)
#include <sys/socket.h>
#include <netdb.h>
#include <unistd.h>
#include <mutex>
#include <map>
#include <string>
inline int64_t hs_b___builtin_tcp_connect(Str host, int64_t port) {
    struct addrinfo hints; memset(&hints, 0, sizeof hints); hints.ai_socktype = SOCK_STREAM; hints.ai_family = AF_UNSPEC;
    struct addrinfo* res = nullptr; char ps[16]; snprintf(ps, sizeof ps, "%lld", (long long)port);
    if (getaddrinfo(host.p, ps, &hints, &res) != 0) return -1;
    int fd = -1;
    for (struct addrinfo* r = res; r; r = r->ai_next) {
        fd = socket(r->ai_family, r->ai_socktype, r->ai_protocol);
        if (fd < 0) continue;
        if (connect(fd, r->ai_addr, r->ai_addrlen) == 0) break;
        close(fd); fd = -1;
    }
    freeaddrinfo(res);
    return fd;
}
inline bool hs_b___builtin_tcp_send(int64_t fd, Str data) {
    if (fd < 0) return false;
    const char* p = data.p; size_t left = strlen(p);
    while (left) { ssize_t n = send((int)fd, p, left, 0); if (n <= 0) return false; p += n; left -= (size_t)n; }
    return true;
}
inline Str hs_b___builtin_tcp_recv(int64_t fd, int64_t size) {
    if (fd < 0 || size <= 0) return Str("");
    char* buf = (char*)hsh_alloc_ex((uint64_t)size + 1);
    ssize_t n = recv((int)fd, buf, (size_t)size, 0);
    if (n <= 0) return Str("");
    buf[n] = 0; return Str(buf);
}
inline void hs_b___builtin_tcp_close(int64_t fd) { if (fd >= 0) close((int)fd); }
#endif
namespace hs { inline std::mutex& atomic_mu() { static std::mutex m; return m; }
               inline std::map<std::string, int64_t>& atomic_map() { static std::map<std::string, int64_t> m; return m; } }
inline int64_t hs_b___builtin_atomic_add(Str n, int64_t v) { std::lock_guard<std::mutex> g(hs::atomic_mu()); int64_t& r = hs::atomic_map()[n.p]; r += v; return r; }
inline int64_t hs_b___builtin_atomic_load(Str n) { std::lock_guard<std::mutex> g(hs::atomic_mu()); return hs::atomic_map()[n.p]; }
inline void hs_b___builtin_atomic_store(Str n, int64_t v) { std::lock_guard<std::mutex> g(hs::atomic_mu()); hs::atomic_map()[n.p] = v; }

namespace hs {
inline Str b64url_encode_raw(const unsigned char* d, size_t n) {
    static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    std::string o; size_t i = 0;
    for (; i + 2 < n; i += 3) { unsigned v = (d[i] << 16) | (d[i+1] << 8) | d[i+2]; o += T[v >> 18]; o += T[(v >> 12) & 63]; o += T[(v >> 6) & 63]; o += T[v & 63]; }
    if (i + 1 == n) { unsigned v = d[i] << 16; o += T[v >> 18]; o += T[(v >> 12) & 63]; }
    else if (i + 2 == n) { unsigned v = (d[i] << 16) | (d[i+1] << 8); o += T[v >> 18]; o += T[(v >> 12) & 63]; o += T[(v >> 6) & 63]; }
    return Str(o);
}
}
inline Str hs_b___builtin_base64url_encode(Str s) { return hs::b64url_encode_raw((const unsigned char*)s.p, strlen(s.p)); }
inline Str hs_b___builtin_base64url_decode(Str s) {
    auto val = [](char c) -> int { if (c >= 'A' && c <= 'Z') return c - 'A'; if (c >= 'a' && c <= 'z') return c - 'a' + 26; if (c >= '0' && c <= '9') return c - '0' + 52; if (c == '-' || c == '+') return 62; if (c == '_' || c == '/') return 63; return -1; };
    std::string o; unsigned acc = 0; int bits = 0;
    for (const char* c = s.p; *c; ++c) { int v = val(*c); if (v < 0) continue; acc = (acc << 6) | (unsigned)v; bits += 6; if (bits >= 8) { bits -= 8; char ch = (char)((acc >> bits) & 0xff); if (!ch) break; o += ch; } }
    return Str(o);
}
inline Str hs_b___builtin_hmac_sha256_b64url(Str key, Str msg) {
    Str hex = Str(hsh_crypto_hmac_sha256(key.p, msg.p));
    std::string raw; const char* h = hex.p;
    auto hv = [](char c) -> int { if (c >= '0' && c <= '9') return c - '0'; if (c >= 'a' && c <= 'f') return c - 'a' + 10; if (c >= 'A' && c <= 'F') return c - 'A' + 10; return -1; };
    for (size_t i = 0; h[i] && h[i+1]; i += 2) { int a = hv(h[i]), b = hv(h[i+1]); if (a < 0 || b < 0) break; raw += (char)(a * 16 + b); }
    return hs::b64url_encode_raw((const unsigned char*)raw.data(), raw.size());
}
inline Str hs_b___builtin_str_replace_all(Str s, Str from, Str to) { return Str(hsh_str_replace(s.p, from.p, to.p)); }
inline Str hs_b___builtin_str_reverse(Str s) { std::string t(s.p); return Str(std::string(t.rbegin(), t.rend())); }
inline bool hs_b___builtin_str_is_numeric(Str s) { if (!*s.p) return false; for (const char* c = s.p; *c; ++c) if (!isdigit((unsigned char)*c) && !(c == s.p && (*c == '-' || *c == '+') && c[1])) return false; return true; }
inline Str hs_b___builtin_str_trim_start(Str s) { return hs_b_string_trim_start(s); }
inline Str hs_b___builtin_str_trim_end(Str s) { return hs_b_string_trim_right(s); }

// ── bootstrap text primitives ────────────────────────────────────────────────────
inline int64_t hs_b_byte_at(Str s, int64_t i) { if (i < 0 || i >= s.size()) return -1; return (int64_t)(unsigned char)s.p[i]; }
inline Str hs_b_str_from_byte(int64_t n) { char* b = (char*)hsh_alloc_ex(2); b[0] = (char)n; b[1] = 0; return Str(b); }
inline bool hs_b_is_alpha_byte(int64_t c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c >= 128; }
inline bool hs_b_is_digit_byte(int64_t c) { return c >= '0' && c <= '9'; }
inline bool hs_b_is_alnum_byte(int64_t c) { return hs_b_is_alpha_byte(c) || hs_b_is_digit_byte(c); }
inline bool hs_b_is_space_byte(int64_t c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; }
inline int64_t hs_b_hash_str(Str s) { uint64_t h = 1469598103934665603ULL; for (const unsigned char* c = (const unsigned char*)s.p; *c; ++c) { h ^= *c; h *= 1099511628211ULL; } return (int64_t)(h & 0x7fffffffffffffffULL); }
namespace hs { struct StrBuf { std::string s; }; }
inline Any hs_b_sb_new() { return Any(new hs::StrBuf()); }
inline void hs_b_sb_push(Any b, Str s) { ((hs::StrBuf*)(intptr_t)b.v)->s.append(s.p); }
inline int64_t hs_b_sb_len(Any b) { return (int64_t)((hs::StrBuf*)(intptr_t)b.v)->s.size(); }
inline Str hs_b_sb_build(Any b) { return Str(((hs::StrBuf*)(intptr_t)b.v)->s); }
inline void hs_b_sb_clear(Any b) { ((hs::StrBuf*)(intptr_t)b.v)->s.clear(); }
// ── function addresses and indirect calls (what lets the runtime itself be written in H#) ──
// `fn_addr(f)` is the C-callable address of the named H# function `f` (0 for anything that is not a plain function);
// `call_ptr0..4(p, a..)` call such an address with 0..4 integer arguments and give back its integer result.
// A function taking/returning only int/pointer values is ABI-compatible with `void*(*)(void*)` thread entries.
template<class F> inline int64_t hs_b_fn_addr(F f) {
    if constexpr (std::is_pointer_v<F> || std::is_function_v<F>) return (int64_t)(intptr_t)f; else return 0;
}
inline int64_t hs_b_call_ptr0(int64_t p) { return p ? ((int64_t(*)())(intptr_t)p)() : 0; }
inline int64_t hs_b_call_ptr1(int64_t p, int64_t a) { return p ? ((int64_t(*)(int64_t))(intptr_t)p)(a) : 0; }
inline int64_t hs_b_call_ptr2(int64_t p, int64_t a, int64_t b) { return p ? ((int64_t(*)(int64_t, int64_t))(intptr_t)p)(a, b) : 0; }
inline int64_t hs_b_call_ptr3(int64_t p, int64_t a, int64_t b, int64_t c) { return p ? ((int64_t(*)(int64_t, int64_t, int64_t))(intptr_t)p)(a, b, c) : 0; }

inline int64_t hs_b_call_ptr4(int64_t p, int64_t a, int64_t b, int64_t c, int64_t d) { return p ? ((int64_t(*)(int64_t, int64_t, int64_t, int64_t))(intptr_t)p)(a, b, c, d) : 0; }
template<class T> inline int64_t hs_b_hash_key(const T& k) {
    if constexpr (std::is_same_v<T, Str>) return hs_b_hash_str(k);
    else if constexpr (std::is_pointer_v<T>) {
        using P = std::remove_pointer_t<T>;
        if constexpr (std::is_base_of_v<hs::EnumBase, P>) return k ? (int64_t)(k->tag * 1315423911LL) & 0x7fffffffffffffffLL : 0;
        else return (int64_t)(((uintptr_t)k >> 3) * 2654435761ULL) & 0x7fffffffffffffffLL;
    }
    else if constexpr (std::is_floating_point_v<T>) { double d = (double)k; int64_t r; memcpy(&r, &d, 8); return r & 0x7fffffffffffffffLL; }
    else return (int64_t)((uint64_t)hs::pack(k) * 11400714819323198485ULL >> 1);
}

// ── methods on `T?` ────────────────────────────────────────────────────────────────
template<class T, class D> inline T hs_m_unwrap_or(const hs::Opt<T>& o, const D& d) { return o.has ? o.v : (T)d; }
template<class T> inline T hs_m_unwrap(const hs::Opt<T>& o) { if (!o.has) hsh_panic("unwrap() on nil"); return o.v; }
template<class T> inline bool hs_m_is_some(const hs::Opt<T>& o) { return o.has; }
template<class T> inline bool hs_m_is_none(const hs::Opt<T>& o) { return !o.has; }

// ═════════════════════════════════════════════════════════════════════════════
// H# 1.0 native additions (all `__builtin_*` hand builtins; names are registered in cg.h# `extra_hand`)
//   posix (edition 2027 `std -> posix`), tcp server, http client with headers, DNS wire client, uuid v5,
//   wrapping / checked integer arithmetic.
// ═════════════════════════════════════════════════════════════════════════════
#if !defined(_WIN32)
#include <fcntl.h>
#include <signal.h>
#include <errno.h>
#include <poll.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <vector>

namespace hs { inline int& posix_err() { static int e = 0; return e; } }

// ── posix ────────────────────────────────────────────────────────────────────
inline int64_t hs_b___builtin_posix_errno() { return hs::posix_err(); }
inline Str hs_b___builtin_posix_strerror(int64_t e) { return Str(std::string(strerror((int)e))); }
inline int64_t hs_b___builtin_posix_getpid() { return (int64_t)getpid(); }
inline int64_t hs_b___builtin_posix_getppid() { return (int64_t)getppid(); }
// every call below returns >= 0 on success and -errno on failure
inline int64_t hs_b___builtin_posix_kill(int64_t pid, int64_t sig) { if (kill((pid_t)pid, (int)sig) == 0) return 0; return -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_open(Str path, int64_t flags, int64_t mode) { int fd = open(path.p, (int)flags, (mode_t)mode); return fd < 0 ? -(int64_t)errno : (int64_t)fd; }
inline int64_t hs_b___builtin_posix_close(int64_t fd) { return close((int)fd) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_write(int64_t fd, Str data) {
    const char* p = data.p; size_t left = strlen(p); int64_t total = 0;
    while (left) { ssize_t n = write((int)fd, p, left); if (n < 0) { if (errno == EINTR) continue; return -(int64_t)errno; } p += n; left -= (size_t)n; total += n; }
    return total;
}
// read: "" on EOF (posix_errno() == 0) and on error (posix_errno() == errno)
inline Str hs_b___builtin_posix_read(int64_t fd, int64_t size) {
    hs::posix_err() = 0;
    if (size <= 0) return Str("");
    char* buf = (char*)hsh_alloc_ex((uint64_t)size + 1);
    ssize_t n;
    do { n = read((int)fd, buf, (size_t)size); } while (n < 0 && errno == EINTR);
    if (n < 0) { hs::posix_err() = errno; return Str(""); }
    buf[n] = 0; return Str(buf);
}
inline int64_t hs_b___builtin_posix_unlink(Str path) { return unlink(path.p) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_rename(Str a, Str b) { return rename(a.p, b.p) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_mkdir(Str path, int64_t mode) { return mkdir(path.p, (mode_t)mode) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_fsync(int64_t fd) { return fsync((int)fd) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_flock(int64_t fd, int64_t op) { return flock((int)fd, (int)op) == 0 ? 0 : -(int64_t)errno; }
inline int64_t hs_b___builtin_posix_stat_size(Str path) { struct stat st; if (stat(path.p, &st) != 0) return -(int64_t)errno; return (int64_t)st.st_size; }

// ── tcp server ───────────────────────────────────────────────────────────────
namespace hs { inline int& tcp_status() { static int s = 0; return s; } }
// listen(host, port, backlog) -> fd, or -1 (errno via posix_errno()). host "" / "0.0.0.0" / "::" = every interface
inline int64_t hs_b___builtin_tcp_listen(Str host, int64_t port, int64_t backlog) {
    struct addrinfo hints; memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_STREAM; hints.ai_family = AF_UNSPEC; hints.ai_flags = AI_PASSIVE;
    struct addrinfo* res = nullptr; char ps[16]; snprintf(ps, sizeof ps, "%lld", (long long)port);
    const char* h = (host.p && host.p[0]) ? host.p : nullptr;
    int rc = getaddrinfo(h, ps, &hints, &res);
    if (rc != 0) { hs::posix_err() = EINVAL; return -1; }
    int fd = -1; int saved = 0;
    for (struct addrinfo* r = res; r; r = r->ai_next) {
        fd = socket(r->ai_family, r->ai_socktype, r->ai_protocol);
        if (fd < 0) { saved = errno; continue; }
        int one = 1; setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
        if (r->ai_family == AF_INET6) { int off = 0; setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &off, sizeof off); }
        if (bind(fd, r->ai_addr, r->ai_addrlen) == 0 && listen(fd, backlog > 0 ? (int)backlog : 128) == 0) break;
        saved = errno; close(fd); fd = -1;
    }
    freeaddrinfo(res);
    if (fd < 0) { hs::posix_err() = saved; return -1; }
    return fd;
}
// the port a listening socket is really bound to (listen(.., 0) picks a free one)
inline int64_t hs_b___builtin_tcp_local_port(int64_t fd) {
    struct sockaddr_storage ss; socklen_t sl = sizeof ss;
    if (getsockname((int)fd, (struct sockaddr*)&ss, &sl) != 0) return -1;
    if (ss.ss_family == AF_INET) return ntohs(((struct sockaddr_in*)&ss)->sin_port);
    if (ss.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6*)&ss)->sin6_port);
    return -1;
}
inline std::string hs_peer_string(int fd) {
    struct sockaddr_storage ss; socklen_t sl = sizeof ss; char ip[INET6_ADDRSTRLEN] = "";
    if (getpeername(fd, (struct sockaddr*)&ss, &sl) != 0) return "";
    int port = 0;
    if (ss.ss_family == AF_INET) { inet_ntop(AF_INET, &((struct sockaddr_in*)&ss)->sin_addr, ip, sizeof ip); port = ntohs(((struct sockaddr_in*)&ss)->sin_port); }
    else if (ss.ss_family == AF_INET6) { inet_ntop(AF_INET6, &((struct sockaddr_in6*)&ss)->sin6_addr, ip, sizeof ip); port = ntohs(((struct sockaddr_in6*)&ss)->sin6_port); }
    return std::string(ip) + ":" + std::to_string(port);
}
// accept(fd, timeout_ms) -> client fd, -1 on error, -2 on timeout (timeout_ms < 0 blocks)
inline int64_t hs_b___builtin_tcp_accept(int64_t fd, int64_t timeout_ms) {
    if (timeout_ms >= 0) {
        struct pollfd pfd = { (int)fd, POLLIN, 0 };
        int pr; do { pr = poll(&pfd, 1, (int)timeout_ms); } while (pr < 0 && errno == EINTR);
        if (pr == 0) return -2;
        if (pr < 0) { hs::posix_err() = errno; return -1; }
    }
    int c; do { c = accept((int)fd, nullptr, nullptr); } while (c < 0 && errno == EINTR);
    if (c < 0) { hs::posix_err() = errno; return -1; }
    int one = 1; setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    return c;
}
inline Str hs_b___builtin_tcp_peer(int64_t fd) { return Str(hs_peer_string((int)fd)); }
inline int64_t hs_b___builtin_tcp_set_timeout(int64_t fd, int64_t ms) {
    struct timeval tv; tv.tv_sec = ms / 1000; tv.tv_usec = (ms % 1000) * 1000;
    int a = setsockopt((int)fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    int b = setsockopt((int)fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
    return (a == 0 && b == 0) ? 0 : -(int64_t)errno;
}
// recv with a status: tcp_status() is 1 = data, 0 = clean EOF, -errno = error (ETIMEDOUT/EAGAIN when SO_RCVTIMEO fired)
inline Str hs_b___builtin_tcp_recv_ex(int64_t fd, int64_t size) {
    hs::tcp_status() = 0;
    if (fd < 0 || size <= 0) { hs::tcp_status() = -EBADF; return Str(""); }
    char* buf = (char*)hsh_alloc_ex((uint64_t)size + 1);
    ssize_t n; do { n = recv((int)fd, buf, (size_t)size, 0); } while (n < 0 && errno == EINTR);
    if (n < 0) { hs::tcp_status() = -errno; return Str(""); }
    if (n == 0) { hs::tcp_status() = 0; return Str(""); }
    hs::tcp_status() = 1; buf[n] = 0; return Str(buf);
}
inline int64_t hs_b___builtin_tcp_status() { return hs::tcp_status(); }

// ── http client with headers, chunked decoding, redirects (plain http:// only — no TLS backend) ──────────────────

// ── TLS client (OpenSSL loaded at run time) ─────────────────────────────────────────────────────────────────────────
// The runtime does not link against OpenSSL: libssl is found with dlopen() the first time an https:// URL is used, so
// programs that never touch https run on machines without it, and a binary built here runs wherever OpenSSL 1.1 / 3
// is installed. The certificate chain AND the host name are always verified (SSL_VERIFY_PEER + SSL_set1_host / ip);
// trust anchors come from the system store, `SSL_CERT_FILE` / `SSL_CERT_DIR`, or `http::tls_ca(path)`.
// Not available in fully static builds (dlopen), where https:// reports a clear error.
#include <dlfcn.h>
namespace hs {
struct TlsApi {
    void *ssl = nullptr, *crypto = nullptr, *ctx = nullptr;
    void* (*TLS_client_method)() = nullptr;
    void* (*SSL_CTX_new)(const void*) = nullptr;
    void (*SSL_CTX_set_verify)(void*, int, void*) = nullptr;
    int (*SSL_CTX_set_default_verify_paths)(void*) = nullptr;
    int (*SSL_CTX_load_verify_locations)(void*, const char*, const char*) = nullptr;
    long (*SSL_CTX_ctrl)(void*, int, long, void*) = nullptr;
    void* (*SSL_new)(void*) = nullptr;
    void (*SSL_free)(void*) = nullptr;
    int (*SSL_set_fd)(void*, int) = nullptr;
    long (*SSL_ctrl)(void*, int, long, void*) = nullptr;
    int (*SSL_set1_host)(void*, const char*) = nullptr;
    void* (*SSL_get0_param)(void*) = nullptr;
    int (*X509_VERIFY_PARAM_set1_ip_asc)(void*, const char*) = nullptr;
    int (*SSL_connect)(void*) = nullptr;
    int (*SSL_read)(void*, void*, int) = nullptr;
    int (*SSL_write)(void*, const void*, int) = nullptr;
    int (*SSL_shutdown)(void*) = nullptr;
    long (*SSL_get_verify_result)(const void*) = nullptr;
    int (*SSL_get_error)(const void*, int) = nullptr;
    unsigned long (*ERR_get_error)() = nullptr;
    void (*ERR_error_string_n)(unsigned long, char*, size_t) = nullptr;
    const char* (*X509_verify_cert_error_string)(long) = nullptr;
    std::string ca_file; bool insecure = false; bool loaded = false; std::string load_error;
};
inline TlsApi& tls_api() { static TlsApi a; return a; }
template<class F> inline bool tls_sym(void* lib, const char* name, F& out) { out = (F)dlsym(lib, name); return out != nullptr; }
inline bool tls_load(std::string& err) {
    TlsApi& a = tls_api();
    if (a.loaded) { err = a.load_error; return a.load_error.empty(); }
    a.loaded = true;
    const char* ssl_names[] = { "libssl.so.3", "libssl.so.1.1", "libssl.so", "libssl.3.dylib", "libssl.dylib", nullptr };
    const char* cr_names[]  = { "libcrypto.so.3", "libcrypto.so.1.1", "libcrypto.so", "libcrypto.3.dylib", "libcrypto.dylib", nullptr };
    for (int i = 0; ssl_names[i] && !a.ssl; i++) a.ssl = dlopen(ssl_names[i], RTLD_NOW | RTLD_GLOBAL);
    for (int i = 0; cr_names[i] && !a.crypto; i++) a.crypto = dlopen(cr_names[i], RTLD_NOW | RTLD_GLOBAL);
    if (!a.ssl || !a.crypto) { a.load_error = "TLS is not available: libssl / libcrypto (OpenSSL 1.1 or 3) were not found on this system"; err = a.load_error; return false; }
    bool ok = tls_sym(a.ssl, "TLS_client_method", a.TLS_client_method) && tls_sym(a.ssl, "SSL_CTX_new", a.SSL_CTX_new) &&
        tls_sym(a.ssl, "SSL_CTX_set_verify", a.SSL_CTX_set_verify) && tls_sym(a.ssl, "SSL_CTX_set_default_verify_paths", a.SSL_CTX_set_default_verify_paths) &&
        tls_sym(a.ssl, "SSL_CTX_load_verify_locations", a.SSL_CTX_load_verify_locations) && tls_sym(a.ssl, "SSL_CTX_ctrl", a.SSL_CTX_ctrl) &&
        tls_sym(a.ssl, "SSL_new", a.SSL_new) && tls_sym(a.ssl, "SSL_free", a.SSL_free) && tls_sym(a.ssl, "SSL_set_fd", a.SSL_set_fd) &&
        tls_sym(a.ssl, "SSL_ctrl", a.SSL_ctrl) && tls_sym(a.ssl, "SSL_set1_host", a.SSL_set1_host) && tls_sym(a.ssl, "SSL_get0_param", a.SSL_get0_param) &&
        tls_sym(a.crypto, "X509_VERIFY_PARAM_set1_ip_asc", a.X509_VERIFY_PARAM_set1_ip_asc) && tls_sym(a.ssl, "SSL_connect", a.SSL_connect) &&
        tls_sym(a.ssl, "SSL_read", a.SSL_read) && tls_sym(a.ssl, "SSL_write", a.SSL_write) && tls_sym(a.ssl, "SSL_shutdown", a.SSL_shutdown) &&
        tls_sym(a.ssl, "SSL_get_verify_result", a.SSL_get_verify_result) && tls_sym(a.ssl, "SSL_get_error", a.SSL_get_error) &&
        tls_sym(a.crypto, "ERR_get_error", a.ERR_get_error) && tls_sym(a.crypto, "ERR_error_string_n", a.ERR_error_string_n) &&
        tls_sym(a.crypto, "X509_verify_cert_error_string", a.X509_verify_cert_error_string);
    if (!ok) { a.load_error = "TLS is not available: the installed OpenSSL does not export the expected API"; err = a.load_error; return false; }
    return true;
}
inline std::string tls_last_error() {
    TlsApi& a = tls_api(); unsigned long e = a.ERR_get_error(); if (!e) return "unknown error";
    char b[256]; a.ERR_error_string_n(e, b, sizeof b); return b;
}
inline void* tls_connect(int fd, const std::string& host, std::string& err) {
    if (!tls_load(err)) return nullptr;
    TlsApi& a = tls_api();
    if (!a.ctx) {
        a.ctx = a.SSL_CTX_new(a.TLS_client_method());
        if (!a.ctx) { err = "TLS: cannot create a context: " + tls_last_error(); return nullptr; }
        a.SSL_CTX_ctrl(a.ctx, 123 /* SSL_CTRL_SET_MIN_PROTO_VERSION */, 0x0303 /* TLS 1.2 */, nullptr);
        a.SSL_CTX_set_verify(a.ctx, a.insecure ? 0 : 1 /* SSL_VERIFY_PEER */, nullptr);
        a.SSL_CTX_set_default_verify_paths(a.ctx);
        if (!a.ca_file.empty() && !a.SSL_CTX_load_verify_locations(a.ctx, a.ca_file.c_str(), nullptr)) { err = "TLS: cannot load the CA file " + a.ca_file; a.ctx = nullptr; return nullptr; }
    }
    void* s = a.SSL_new(a.ctx);
    if (!s) { err = "TLS: cannot create a session: " + tls_last_error(); return nullptr; }
    a.SSL_set_fd(s, fd);
    unsigned char b4[16]; bool is_ip = inet_pton(AF_INET, host.c_str(), b4) == 1 || inet_pton(AF_INET6, host.c_str(), b4) == 1;
    if (!is_ip) a.SSL_ctrl(s, 55 /* SSL_CTRL_SET_TLSEXT_HOSTNAME */, 0, (void*)host.c_str());
    if (!a.insecure) { if (is_ip) a.X509_VERIFY_PARAM_set1_ip_asc(a.SSL_get0_param(s), host.c_str()); else a.SSL_set1_host(s, host.c_str()); }
    int rc = a.SSL_connect(s);
    if (rc != 1) {
        long vr = a.SSL_get_verify_result(s);
        if (vr != 0) err = std::string("TLS certificate verification failed: ") + a.X509_verify_cert_error_string(vr);
        else err = "TLS handshake failed: " + tls_last_error();
        a.SSL_free(s); return nullptr;
    }
    return s;
}
inline ssize_t tls_read(void* s, void* b, size_t n) {
    TlsApi& a = tls_api(); int r = a.SSL_read(s, b, (int)n);
    if (r > 0) return r;
    int e = a.SSL_get_error(s, r);
    if (e == 6 /* SSL_ERROR_ZERO_RETURN */) return 0;
    if (e == 5 /* SSL_ERROR_SYSCALL */ && r == 0) return 0;      // peer closed without close_notify (common with Connection: close)
    if (e == 1 /* SSL_ERROR_SSL */) { unsigned long q = a.ERR_get_error(); if ((q & 0x7FFFFF) == 294 /* SSL_R_UNEXPECTED_EOF_WHILE_READING (OpenSSL 3) */) return 0; }
    return -1;
}
inline ssize_t tls_write(void* s, const void* b, size_t n) { TlsApi& a = tls_api(); int r = a.SSL_write(s, b, (int)n); return r > 0 ? r : -1; }
inline void tls_close(void* s) { TlsApi& a = tls_api(); a.SSL_shutdown(s); a.SSL_free(s); }
}
namespace hs {
struct HttpResult { int status = 0; std::string body, headers, error; };
inline HttpResult& http_last() { static HttpResult r; return r; }
inline std::string lower_s(std::string s) { for (auto& c : s) c = (char)tolower((unsigned char)c); return s; }
inline bool http_header_ok(const std::string& line) {
    size_t c = line.find(':'); if (c == std::string::npos || c == 0) return false;
    for (size_t i = 0; i < line.size(); i++) { unsigned char ch = (unsigned char)line[i]; if (ch == '\r' || ch == '\n' || ch == 0) return false; }
    for (size_t i = 0; i < c; i++) { unsigned char ch = (unsigned char)line[i]; if (ch <= 32 || ch == 127) return false; }
    return true;
}
inline std::string http_dechunk(const std::string& in) {
    std::string out; size_t i = 0;
    while (i < in.size()) {
        size_t e = in.find("\r\n", i); if (e == std::string::npos) break;
        unsigned long n = strtoul(in.substr(i, e - i).c_str(), nullptr, 16);
        i = e + 2; if (n == 0) break;
        if (i + n > in.size()) { out.append(in, i, std::string::npos); break; }
        out.append(in, i, n); i += n + 2;
    }
    return out;
}
inline HttpResult http_once(const std::string& method, const std::string& url, const std::vector<std::string>& hdrs, const std::string& body, int timeout_ms, std::string& location) {
    HttpResult R; location.clear();
    bool use_tls = url.compare(0, 8, "https://") == 0;
    if (!use_tls && url.compare(0, 7, "http://") != 0) { R.error = "unsupported URL scheme (expected http:// or https://)"; return R; }
    std::string rest = url.substr(use_tls ? 8 : 7); size_t sl = rest.find('/');
    std::string hp = sl == std::string::npos ? rest : rest.substr(0, sl);
    std::string path = sl == std::string::npos ? "/" : rest.substr(sl);
    std::string host = hp, port = use_tls ? "443" : "80";
    if (!hp.empty() && hp[0] == '[') { size_t rb = hp.find(']'); host = hp.substr(1, rb == std::string::npos ? std::string::npos : rb - 1); if (rb != std::string::npos && rb + 1 < hp.size() && hp[rb + 1] == ':') port = hp.substr(rb + 2); }
    else { size_t c = hp.rfind(':'); if (c != std::string::npos) { host = hp.substr(0, c); port = hp.substr(c + 1); } }
    if (host.empty()) { R.error = "empty host"; return R; }
    struct addrinfo hints; memset(&hints, 0, sizeof hints); hints.ai_family = AF_UNSPEC; hints.ai_socktype = SOCK_STREAM;
    struct addrinfo* res = nullptr;
    if (getaddrinfo(host.c_str(), port.c_str(), &hints, &res) != 0 || !res) { R.error = "DNS resolution failed"; return R; }
    int fd = -1, saved = 0;
    for (struct addrinfo* a = res; a; a = a->ai_next) {
        fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol); if (fd < 0) { saved = errno; continue; }
        int fl = fcntl(fd, F_GETFL, 0); fcntl(fd, F_SETFL, fl | O_NONBLOCK);
        int rc = connect(fd, a->ai_addr, a->ai_addrlen);
        if (rc < 0 && errno == EINPROGRESS) {
            struct pollfd pf = { fd, POLLOUT, 0 };
            if (poll(&pf, 1, timeout_ms) == 1) { int er = 0; socklen_t el = sizeof er; getsockopt(fd, SOL_SOCKET, SO_ERROR, &er, &el); if (er == 0) rc = 0; else errno = er; } else errno = ETIMEDOUT;
        }
        if (rc == 0) { fcntl(fd, F_SETFL, fl); break; }
        saved = errno; close(fd); fd = -1;
    }
    freeaddrinfo(res);
    if (fd < 0) { R.error = std::string("connection failed: ") + strerror(saved); return R; }
    struct timeval tv; tv.tv_sec = timeout_ms / 1000; tv.tv_usec = (timeout_ms % 1000) * 1000;
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv); setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
    void* ssl = nullptr;
    if (use_tls) { std::string terr; ssl = tls_connect(fd, host, terr); if (!ssl) { R.error = terr; close(fd); return R; } }
    bool has_host = false, has_ua = false, has_cl = false;
    std::string req = method + " " + path + " HTTP/1.1\r\n", extra;
    for (auto& h : hdrs) {
        std::string nm = lower_s(h.substr(0, h.find(':')));
        if (nm == "host") has_host = true; else if (nm == "user-agent") has_ua = true; else if (nm == "content-length") has_cl = true;
        if (nm == "connection" || nm == "content-length" || nm == "transfer-encoding") continue;
        extra += h + "\r\n";
    }
    if (!has_host) req += "Host: " + hp + "\r\n";
    if (!has_ua) req += "User-Agent: hsharp/1.0\r\n";
    req += extra + "Connection: close\r\n";
    (void)has_cl;
    if (!body.empty() || method == "POST" || method == "PUT" || method == "PATCH") req += "Content-Length: " + std::to_string(body.size()) + "\r\n";
    req += "\r\n"; req += body;
    size_t sent = 0;
    while (sent < req.size()) { ssize_t w = ssl ? tls_write(ssl, req.data() + sent, req.size() - sent) : send(fd, req.data() + sent, req.size() - sent, MSG_NOSIGNAL); if (w < 0) { if (!ssl && errno == EINTR) continue; R.error = std::string("write failed: ") + (ssl ? "TLS error" : strerror(errno)); if (ssl) tls_close(ssl); close(fd); return R; } sent += (size_t)w; }
    std::string raw; char buf[8192];
    for (;;) { ssize_t n = ssl ? tls_read(ssl, buf, sizeof buf) : recv(fd, buf, sizeof buf, 0); if (n < 0) { if (!ssl && errno == EINTR) continue; R.error = std::string("read failed: ") + (ssl ? "TLS error" : strerror(errno)); if (ssl) tls_close(ssl); close(fd); return R; } if (n == 0) break; raw.append(buf, (size_t)n); }
    if (ssl) tls_close(ssl);
    close(fd);
    size_t sep = raw.find("\r\n\r\n");
    if (raw.compare(0, 5, "HTTP/") != 0 || sep == std::string::npos) { R.error = "malformed HTTP response"; return R; }
    R.headers = raw.substr(0, sep); R.body = raw.substr(sep + 4);
    size_t sp1 = R.headers.find(' '); R.status = sp1 == std::string::npos ? 0 : atoi(R.headers.c_str() + sp1 + 1);
    std::string lh = lower_s(R.headers);
    size_t te = lh.find("\r\ntransfer-encoding:");
    if (te != std::string::npos && lh.find("chunked", te) != std::string::npos && lh.find("chunked", te) < lh.find("\r\n", te + 2)) R.body = http_dechunk(R.body);
    size_t lp = lh.find("\r\nlocation:");
    if (lp != std::string::npos) { size_t s = lp + 11, e = R.headers.find("\r\n", s); location = R.headers.substr(s, e == std::string::npos ? std::string::npos : e - s); while (!location.empty() && location[0] == ' ') location.erase(0, 1); }
    return R;
}
inline HttpResult http_run(const std::string& method, std::string url, const std::string& headers, std::string body, int timeout_ms, int max_redirects) {
    std::vector<std::string> hd; size_t i = 0;
    while (i <= headers.size()) {
        size_t e = headers.find('\n', i); if (e == std::string::npos) e = headers.size();
        std::string line = headers.substr(i, e - i); while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
        if (!line.empty()) { if (!http_header_ok(line)) { HttpResult r; r.error = "invalid header line (need `Name: value`, no control characters): " + line; return r; } hd.push_back(line); }
        i = e + 1;
    }
    std::string m = method;
    for (int hop = 0;; hop++) {
        std::string loc; HttpResult r = http_once(m, url, hd, body, timeout_ms, loc);
        bool redir = r.error.empty() && (r.status == 301 || r.status == 302 || r.status == 303 || r.status == 307 || r.status == 308) && !loc.empty() && hop < max_redirects;
        if (!redir) return r;
        if (loc.compare(0, 7, "http://") == 0 || loc.compare(0, 8, "https://") == 0) url = loc;
        else if (loc[0] == '/') { size_t sl = url.find('/', url.compare(0, 8, "https://") == 0 ? 8 : 7); url = (sl == std::string::npos ? url : url.substr(0, sl)) + loc; }
        else return r;
        if (r.status == 303 || ((r.status == 301 || r.status == 302) && m == "POST")) { m = "GET"; body.clear(); }
    }
}
}
// do(method, url, headers("Name: v\n..."), body, timeout_ms, max_redirects) -> status; 0 = the request itself failed (http_body() = reason)
inline int64_t hs_b___builtin_http_do(Str method, Str url, Str headers, Str body, int64_t timeout_ms, int64_t max_redirects) {
    hs::HttpResult r = hs::http_run(method.p[0] ? method.p : "GET", url.p, headers.p, body.p, (int)(timeout_ms > 0 ? timeout_ms : 15000), (int)max_redirects);
    hs::http_last() = r;
    return r.error.empty() ? r.status : 0;
}
inline Str hs_b___builtin_http_body() { auto& r = hs::http_last(); return Str(r.error.empty() ? r.body : r.error); }
inline Str hs_b___builtin_http_resp_headers() { return Str(hs::http_last().headers); }
// https configuration: extra CA bundle (PEM file), and the explicit dev-only switch that turns verification off
inline void hs_b___builtin_tls_set_ca(Str path) { hs::tls_api().ca_file = path.p; hs::tls_api().ctx = nullptr; }
inline void hs_b___builtin_tls_set_insecure(bool on) { hs::tls_api().insecure = on; hs::tls_api().ctx = nullptr; }
// "" when TLS can be used, otherwise why not
inline Str hs_b___builtin_tls_status() { std::string e; return hs::tls_load(e) ? Str("") : Str(e); }
#endif

#if !defined(_WIN32)
// ── DNS wire-protocol client (RFC 1035): A AAAA NS CNAME PTR MX TXT SRV SOA over UDP, TCP retry on truncation ──────────────
namespace hs {
inline bool dns_read_name(const unsigned char* b, size_t len, size_t& pos, std::string& out) {
    out.clear(); size_t p = pos; bool jumped = false; int guard = 0;
    for (;;) {
        if (p >= len || ++guard > 128) return false;
        unsigned c = b[p];
        if (c == 0) { p++; break; }
        if ((c & 0xC0) == 0xC0) { if (p + 1 >= len) return false; size_t off = ((c & 0x3F) << 8) | b[p + 1]; if (!jumped) pos = p + 2; jumped = true; p = off; continue; }
        if (c > 63 || p + 1 + c > len) return false;
        out.append((const char*)b + p + 1, c); out += '.'; p += 1 + c;
    }
    if (!jumped) pos = p;
    if (out.empty()) out = ".";
    return true;
}
inline std::string dns_exchange(const std::string& server, const std::vector<unsigned char>& q, int timeout_ms, bool tcp, std::string& err) {
    struct addrinfo hints; memset(&hints, 0, sizeof hints); hints.ai_family = AF_UNSPEC; hints.ai_socktype = tcp ? SOCK_STREAM : SOCK_DGRAM;
    struct addrinfo* res = nullptr;
    if (getaddrinfo(server.c_str(), "53", &hints, &res) != 0 || !res) { err = "cannot resolve DNS server address"; return ""; }
    int fd = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
    if (fd < 0) { err = strerror(errno); freeaddrinfo(res); return ""; }
    struct timeval tv; tv.tv_sec = timeout_ms / 1000; tv.tv_usec = (timeout_ms % 1000) * 1000;
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv); setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
    if (connect(fd, res->ai_addr, res->ai_addrlen) != 0) { err = std::string("connect: ") + strerror(errno); close(fd); freeaddrinfo(res); return ""; }
    freeaddrinfo(res);
    std::string out;
    if (!tcp) {
        if (send(fd, q.data(), q.size(), 0) < 0) { err = strerror(errno); close(fd); return ""; }
        unsigned char buf[4096]; ssize_t n = recv(fd, buf, sizeof buf, 0);
        if (n < 0) { err = (errno == EAGAIN || errno == EWOULDBLOCK) ? "timeout" : strerror(errno); close(fd); return ""; }
        out.assign((char*)buf, (size_t)n);
    } else {
        std::string m; m += (char)(q.size() >> 8); m += (char)(q.size() & 255); m.append((const char*)q.data(), q.size());
        if (send(fd, m.data(), m.size(), MSG_NOSIGNAL) < 0) { err = strerror(errno); close(fd); return ""; }
        unsigned char lb[2]; size_t got = 0;
        while (got < 2) { ssize_t n = recv(fd, lb + got, 2 - got, 0); if (n <= 0) { err = "tcp read failed"; close(fd); return ""; } got += (size_t)n; }
        size_t want = ((size_t)lb[0] << 8) | lb[1]; std::string body; char buf[4096];
        while (body.size() < want) { ssize_t n = recv(fd, buf, std::min(sizeof buf, want - body.size()), 0); if (n <= 0) { err = "tcp read failed"; close(fd); return ""; } body.append(buf, (size_t)n); }
        out = body;
    }
    close(fd); return out;
}
inline std::string dns_query(const std::string& server, const std::string& name, int qtype, int timeout_ms) {
    std::vector<unsigned char> q; unsigned id = (unsigned)(rand() ^ (int)getpid());
    q.push_back((unsigned char)(id >> 8)); q.push_back((unsigned char)id); q.push_back(0x01); q.push_back(0x00);
    q.push_back(0); q.push_back(1); for (int i = 0; i < 6; i++) q.push_back(0);
    size_t i = 0; std::string n = name; while (!n.empty() && n.back() == '.') n.pop_back();
    if (n.empty()) return "!empty name";
    while (i <= n.size()) {
        size_t e = n.find('.', i); if (e == std::string::npos) e = n.size();
        size_t l = e - i; if (l == 0 || l > 63) return "!invalid domain name";
        q.push_back((unsigned char)l); for (size_t k = i; k < e; k++) q.push_back((unsigned char)n[k]);
        i = e + 1;
    }
    q.push_back(0); q.push_back((unsigned char)(qtype >> 8)); q.push_back((unsigned char)qtype); q.push_back(0); q.push_back(1);
    std::string err; std::string r = dns_exchange(server, q, timeout_ms, false, err);
    if (r.empty() && !err.empty()) return "!" + err;
    if (r.size() >= 12 && (((unsigned char)r[2]) & 0x02)) { r = dns_exchange(server, q, timeout_ms, true, err); if (r.empty()) return "!" + (err.empty() ? std::string("empty reply") : err); }
    const unsigned char* b = (const unsigned char*)r.data(); size_t len = r.size();
    if (len < 12 || (((unsigned)b[0] << 8) | b[1]) != (id & 0xffff)) return "!malformed or mismatched DNS reply";
    int rcode = b[3] & 0x0F; unsigned qd = (b[4] << 8) | b[5], an = (b[6] << 8) | b[7];
    if (rcode == 3) return "!NXDOMAIN"; if (rcode == 2) return "!SERVFAIL"; if (rcode == 5) return "!REFUSED"; if (rcode != 0) return "!DNS error rcode " + std::to_string(rcode);
    size_t pos = 12; std::string tmp;
    for (unsigned k = 0; k < qd; k++) { if (!dns_read_name(b, len, pos, tmp) || pos + 4 > len) return "!malformed question"; pos += 4; }
    std::string out;
    for (unsigned k = 0; k < an; k++) {
        std::string nm; if (!dns_read_name(b, len, pos, nm) || pos + 10 > len) return out.empty() ? "!malformed answer" : out;
        unsigned t = (b[pos] << 8) | b[pos + 1]; unsigned rl = (b[pos + 8] << 8) | b[pos + 9]; pos += 10;
        if (pos + rl > len) break; size_t rd = pos; std::string v, tn;
        if (t == 1 && rl == 4) { char ip[INET_ADDRSTRLEN]; inet_ntop(AF_INET, b + rd, ip, sizeof ip); out += std::string("A\t") + ip + "\n"; }
        else if (t == 28 && rl == 16) { char ip[INET6_ADDRSTRLEN]; inet_ntop(AF_INET6, b + rd, ip, sizeof ip); out += std::string("AAAA\t") + ip + "\n"; }
        else if (t == 2 || t == 5 || t == 12) { size_t p2 = rd; if (dns_read_name(b, len, p2, v)) out += std::string(t == 2 ? "NS" : t == 5 ? "CNAME" : "PTR") + "\t" + v + "\n"; }
        else if (t == 15 && rl >= 3) { size_t p2 = rd + 2; if (dns_read_name(b, len, p2, v)) out += "MX\t" + std::to_string((b[rd] << 8) | b[rd + 1]) + " " + v + "\n"; }
        else if (t == 33 && rl >= 7) { size_t p2 = rd + 6; if (dns_read_name(b, len, p2, v)) out += "SRV\t" + std::to_string((b[rd] << 8) | b[rd + 1]) + " " + std::to_string((b[rd + 2] << 8) | b[rd + 3]) + " " + std::to_string((b[rd + 4] << 8) | b[rd + 5]) + " " + v + "\n"; }
        else if (t == 16) { size_t p2 = rd; std::string txt; while (p2 < rd + rl) { unsigned l = b[p2++]; if (p2 + l > rd + rl) break; txt.append((const char*)b + p2, l); p2 += l; } out += "TXT\t" + txt + "\n"; }
        else if (t == 6) { size_t p2 = rd; std::string m1, m2; if (dns_read_name(b, len, p2, m1) && dns_read_name(b, len, p2, m2) && p2 + 20 <= len) { unsigned ser = ((unsigned)b[p2] << 24) | (b[p2+1] << 16) | (b[p2+2] << 8) | b[p2+3]; out += "SOA\t" + m1 + " " + m2 + " " + std::to_string(ser) + "\n"; } }
        pos = rd + rl;
    }
    return out;
}
}
// query(server, name, qtype, timeout_ms) -> "TYPE\tvalue\n..." ; a leading "!" means failure ("!NXDOMAIN", "!timeout", ...)
inline Str hs_b___builtin_dns_query(Str server, Str name, int64_t qtype, int64_t timeout_ms) { return Str(hs::dns_query(server.p, name.p, (int)qtype, (int)(timeout_ms > 0 ? timeout_ms : 3000))); }
inline Str hs_b___builtin_dns_system_server() {
    FILE* f = fopen("/etc/resolv.conf", "r"); std::string srv;
    if (f) { char line[512]; while (fgets(line, sizeof line, f)) { char a[64], b[256]; if (sscanf(line, "%63s %255s", a, b) == 2 && strcmp(a, "nameserver") == 0) { srv = b; break; } } fclose(f); }
    return Str(srv.empty() ? std::string("1.1.1.1") : srv);
}
// getaddrinfo, no shell: one address per line
inline Str hs_b___builtin_dns_resolve_all(Str host) {
    struct addrinfo hints; memset(&hints, 0, sizeof hints); hints.ai_family = AF_UNSPEC; hints.ai_socktype = SOCK_STREAM;
    struct addrinfo* res = nullptr; std::string out;
    if (getaddrinfo(host.p, nullptr, &hints, &res) != 0) return Str("");
    for (struct addrinfo* r = res; r; r = r->ai_next) {
        char ip[INET6_ADDRSTRLEN] = "";
        if (r->ai_family == AF_INET) inet_ntop(AF_INET, &((struct sockaddr_in*)r->ai_addr)->sin_addr, ip, sizeof ip);
        else if (r->ai_family == AF_INET6) inet_ntop(AF_INET6, &((struct sockaddr_in6*)r->ai_addr)->sin6_addr, ip, sizeof ip);
        else continue;
        std::string s = ip; if (out.find(s + "\n") == std::string::npos) out += s + "\n";
    }
    freeaddrinfo(res); return Str(out);
}
inline Str hs_b___builtin_dns_reverse(Str ip) {
    struct sockaddr_storage ss; memset(&ss, 0, sizeof ss); socklen_t sl;
    if (inet_pton(AF_INET, ip.p, &((struct sockaddr_in*)&ss)->sin_addr) == 1) { ss.ss_family = AF_INET; sl = sizeof(struct sockaddr_in); }
    else if (inet_pton(AF_INET6, ip.p, &((struct sockaddr_in6*)&ss)->sin6_addr) == 1) { ss.ss_family = AF_INET6; sl = sizeof(struct sockaddr_in6); }
    else return Str("");
    char host[NI_MAXHOST]; if (getnameinfo((struct sockaddr*)&ss, sl, host, sizeof host, nullptr, 0, NI_NAMEREQD) != 0) return Str("");
    return Str(std::string(host));
}
// inet_pton based address validation / canonical form
inline bool hs_b___builtin_ip_is_v4(Str s) { unsigned char b[4]; return inet_pton(AF_INET, s.p, b) == 1; }
inline bool hs_b___builtin_ip_is_v6(Str s) { unsigned char b[16]; return inet_pton(AF_INET6, s.p, b) == 1; }
inline Str hs_b___builtin_ip_normalize_v6(Str s) { unsigned char b[16]; if (inet_pton(AF_INET6, s.p, b) != 1) return Str(""); char o[INET6_ADDRSTRLEN]; inet_ntop(AF_INET6, b, o, sizeof o); return Str(std::string(o)); }
#endif

// ── uuid v5 (RFC 4122, SHA-1 of namespace ++ name) ──────────────────────────────────────────────────────────────────
namespace hs {
inline void sha1_raw(const unsigned char* d, size_t n, unsigned char out[20]) {
    uint32_t h0 = 0x67452301, h1 = 0xEFCDAB89, h2 = 0x98BADCFE, h3 = 0x10325476, h4 = 0xC3D2E1F0;
    std::string m((const char*)d, n); m += (char)0x80; while (m.size() % 64 != 56) m += (char)0;
    uint64_t bits = (uint64_t)n * 8; for (int i = 7; i >= 0; i--) m += (char)((bits >> (i * 8)) & 0xff);
    auto rol = [](uint32_t x, int c) { return (x << c) | (x >> (32 - c)); };
    for (size_t o = 0; o < m.size(); o += 64) {
        uint32_t w[80];
        for (int i = 0; i < 16; i++) w[i] = ((uint32_t)(unsigned char)m[o + i * 4] << 24) | ((uint32_t)(unsigned char)m[o + i * 4 + 1] << 16) | ((uint32_t)(unsigned char)m[o + i * 4 + 2] << 8) | (uint32_t)(unsigned char)m[o + i * 4 + 3];
        for (int i = 16; i < 80; i++) w[i] = rol(w[i-3] ^ w[i-8] ^ w[i-14] ^ w[i-16], 1);
        uint32_t a = h0, b = h1, c = h2, dd = h3, e = h4;
        for (int i = 0; i < 80; i++) {
            uint32_t f, k;
            if (i < 20) { f = (b & c) | (~b & dd); k = 0x5A827999; } else if (i < 40) { f = b ^ c ^ dd; k = 0x6ED9EBA1; }
            else if (i < 60) { f = (b & c) | (b & dd) | (c & dd); k = 0x8F1BBCDC; } else { f = b ^ c ^ dd; k = 0xCA62C1D6; }
            uint32_t t = rol(a, 5) + f + e + k + w[i]; e = dd; dd = c; c = rol(b, 30); b = a; a = t;
        }
        h0 += a; h1 += b; h2 += c; h3 += dd; h4 += e;
    }
    uint32_t hv[5] = { h0, h1, h2, h3, h4 };
    for (int i = 0; i < 5; i++) { out[i*4] = (unsigned char)(hv[i] >> 24); out[i*4+1] = (unsigned char)(hv[i] >> 16); out[i*4+2] = (unsigned char)(hv[i] >> 8); out[i*4+3] = (unsigned char)hv[i]; }
}
}
// "" when `ns` is not a UUID
inline Str hs_b___builtin_uuid_v5(Str ns, Str name) {
    unsigned char nb[16]; int cnt = 0, hi = -1;
    for (const char* c = ns.p; *c; ++c) {
        if (*c == '-') continue; int v = isdigit((unsigned char)*c) ? *c - '0' : (*c >= 'a' && *c <= 'f') ? *c - 'a' + 10 : (*c >= 'A' && *c <= 'F') ? *c - 'A' + 10 : -1;
        if (v < 0 || cnt >= 16) return Str("");
        if (hi < 0) hi = v; else { nb[cnt++] = (unsigned char)(hi * 16 + v); hi = -1; }
    }
    if (cnt != 16 || hi >= 0) return Str("");
    std::string in((const char*)nb, 16); in += name.p;
    unsigned char h[20]; hs::sha1_raw((const unsigned char*)in.data(), in.size(), h);
    h[6] = (unsigned char)((h[6] & 0x0f) | 0x50); h[8] = (unsigned char)((h[8] & 0x3f) | 0x80);
    char o[40]; snprintf(o, sizeof o, "%02x%02x%02x%02x-%02x%02x-%02x%02x-%02x%02x-%02x%02x%02x%02x%02x%02x", h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7],h[8],h[9],h[10],h[11],h[12],h[13],h[14],h[15]);
    return Str(std::string(o));
}

// ── wrapping / checked integer arithmetic (std -> num) ──────────────────────────────────────────────────────────────
inline int64_t hs_b___builtin_num_wrapping_add(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
inline int64_t hs_b___builtin_num_wrapping_sub(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
inline int64_t hs_b___builtin_num_wrapping_mul(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
inline bool hs_b___builtin_num_add_overflows(int64_t a, int64_t b) { int64_t r; return __builtin_add_overflow(a, b, &r); }
inline bool hs_b___builtin_num_sub_overflows(int64_t a, int64_t b) { int64_t r; return __builtin_sub_overflow(a, b, &r); }
inline bool hs_b___builtin_num_mul_overflows(int64_t a, int64_t b) { int64_t r; return __builtin_mul_overflow(a, b, &r); }
inline int64_t hs_b___builtin_num_u32(int64_t a) { return (int64_t)(uint32_t)(uint64_t)a; }
inline int64_t hs_b___builtin_num_i32(int64_t a) { return (int64_t)(int32_t)(uint32_t)(uint64_t)a; }
inline int64_t hs_b___builtin_num_add_u32(int64_t a, int64_t b) { return (int64_t)(uint32_t)((uint32_t)a + (uint32_t)b); }
inline int64_t hs_b___builtin_num_sub_u32(int64_t a, int64_t b) { return (int64_t)(uint32_t)((uint32_t)a - (uint32_t)b); }
inline int64_t hs_b___builtin_num_mul_u32(int64_t a, int64_t b) { return (int64_t)(uint32_t)((uint32_t)a * (uint32_t)b); }
inline int64_t hs_b___builtin_num_shl_u32(int64_t a, int64_t n) { return n >= 32 || n < 0 ? 0 : (int64_t)(uint32_t)((uint32_t)a << n); }
inline int64_t hs_b___builtin_num_shr_u32(int64_t a, int64_t n) { return n >= 32 || n < 0 ? 0 : (int64_t)((uint32_t)a >> n); }
inline int64_t hs_b___builtin_num_rotl32(int64_t a, int64_t n) { uint32_t x = (uint32_t)a; n &= 31; return (int64_t)(uint32_t)(n ? (x << n) | (x >> (32 - n)) : x); }
inline int64_t hs_b___builtin_num_rotr32(int64_t a, int64_t n) { uint32_t x = (uint32_t)a; n &= 31; return (int64_t)(uint32_t)(n ? (x >> n) | (x << (32 - n)) : x); }
inline int64_t hs_b___builtin_num_rotl64(int64_t a, int64_t n) { uint64_t x = (uint64_t)a; n &= 63; return (int64_t)(n ? (x << n) | (x >> (64 - n)) : x); }
inline int64_t hs_b___builtin_num_rotr64(int64_t a, int64_t n) { uint64_t x = (uint64_t)a; n &= 63; return (int64_t)(n ? (x >> n) | (x << (64 - n)) : x); }
inline int64_t hs_b___builtin_num_shr_u64(int64_t a, int64_t n) { return n >= 64 || n < 0 ? 0 : (int64_t)((uint64_t)a >> n); }
inline int64_t hs_b___builtin_num_div_u64(int64_t a, int64_t b) { return b == 0 ? 0 : (int64_t)((uint64_t)a / (uint64_t)b); }
inline int64_t hs_b___builtin_num_rem_u64(int64_t a, int64_t b) { return b == 0 ? 0 : (int64_t)((uint64_t)a % (uint64_t)b); }
inline int64_t hs_b___builtin_num_popcount(int64_t a) { return (int64_t)__builtin_popcountll((unsigned long long)a); }
inline int64_t hs_b___builtin_num_clz(int64_t a) { return a == 0 ? 64 : (int64_t)__builtin_clzll((unsigned long long)a); }
inline int64_t hs_b___builtin_num_ctz(int64_t a) { return a == 0 ? 64 : (int64_t)__builtin_ctzll((unsigned long long)a); }

#if !defined(_WIN32)

// ── structured concurrency (edition 2027 `std -> conc`) ───────────────────────────────────────────────────────────────
// Task groups with a cancellation scope, channels, and cancel-aware sleeping. Blocking calls poll in 2 ms slices, so a
// cancelled group is noticed promptly without a wake-up web between objects. Values travel through channels as 64-bit slots
// (`Any`), which is what every H# value already is: ints, floats, bools, string pointers and struct pointers.
namespace hs {
struct CGroup { std::mutex m; int running = 0; bool cancelled = false; int64_t parent = 0; std::string err; };
struct CChan  { std::mutex m; std::condition_variable cv; std::deque<int64_t> q; int64_t cap = 0; bool closed = false; uint64_t sent = 0, taken = 0; };
inline std::mutex& conc_reg() { static std::mutex m; return m; }
inline std::vector<std::shared_ptr<CGroup>>& conc_groups() { static std::vector<std::shared_ptr<CGroup>> v; return v; }
inline std::vector<std::shared_ptr<CChan>>& conc_chans() { static std::vector<std::shared_ptr<CChan>> v; return v; }
inline std::shared_ptr<CGroup> conc_group(int64_t id) { std::lock_guard<std::mutex> l(conc_reg()); auto& v = conc_groups(); return (id < 1 || id > (int64_t)v.size()) ? nullptr : v[(size_t)id - 1]; }
inline std::shared_ptr<CChan> conc_chan(int64_t id) { std::lock_guard<std::mutex> l(conc_reg()); auto& v = conc_chans(); return (id < 1 || id > (int64_t)v.size()) ? nullptr : v[(size_t)id - 1]; }
inline bool conc_cancelled(int64_t gid) {
    for (int guard = 0; gid > 0 && guard < 64; guard++) {
        auto g = conc_group(gid); if (!g) return false;
        int64_t parent; { std::lock_guard<std::mutex> l(g->m); if (g->cancelled) return true; parent = g->parent; }
        gid = parent;
    }
    return false;
}
inline int64_t& conc_last() { static thread_local int64_t v = 0; return v; }
using ConcClock = std::chrono::steady_clock;
inline bool conc_expired(bool has, ConcClock::time_point dl) { return has && ConcClock::now() >= dl; }
// 1 = predicate true, 0 = timeout, -2 = cancelled
template<class P> inline int conc_wait(std::unique_lock<std::mutex>& lk, std::condition_variable& cv, int64_t gid, bool has, ConcClock::time_point dl, P pred) {
    for (;;) {
        if (pred()) return 1;
        if (conc_cancelled(gid)) return -2;
        if (conc_expired(has, dl)) return 0;
        cv.wait_for(lk, std::chrono::milliseconds(2));
    }
}
}
inline int64_t hs_b___builtin_conc_group_new(int64_t parent) {
    auto g = std::make_shared<hs::CGroup>(); g->parent = parent;
    std::lock_guard<std::mutex> l(hs::conc_reg()); hs::conc_groups().push_back(g); return (int64_t)hs::conc_groups().size();
}
// runs `f` (an H# `fn() -> err`) on its own thread. The first task that returns a non-empty error cancels the group.
template<class F> inline void hs_b___builtin_conc_group_spawn(int64_t gid, F f) {
    auto g = hs::conc_group(gid); if (!g) return;
    { std::lock_guard<std::mutex> l(g->m); g->running++; }
    std::thread([g, f]() mutable {
        Str e;
        try { e = f(); } catch (...) { e = Str("task failed"); }
        std::lock_guard<std::mutex> l(g->m);
        if (e.p && e.p[0] && g->err.empty()) { g->err = e.p; g->cancelled = true; }
        g->running--;
    }).detach();
}
inline void hs_b___builtin_conc_group_cancel(int64_t gid) { auto g = hs::conc_group(gid); if (g) { std::lock_guard<std::mutex> l(g->m); g->cancelled = true; } }
inline bool hs_b___builtin_conc_group_cancelled(int64_t gid) { return hs::conc_cancelled(gid); }
inline Str hs_b___builtin_conc_group_error(int64_t gid) { auto g = hs::conc_group(gid); if (!g) return Str(""); std::lock_guard<std::mutex> l(g->m); return Str(g->err); }
// 1 = every task finished, 0 = timed out (group cancelled, tasks stopped), -3 = timed out and a task ignored the cancellation
inline int64_t hs_b___builtin_conc_group_join(int64_t gid, int64_t timeout_ms) {
    auto g = hs::conc_group(gid); if (!g) return 1;
    bool has = timeout_ms >= 0; auto dl = hs::ConcClock::now() + std::chrono::milliseconds(has ? timeout_ms : 0);
    auto running = [&]() { std::lock_guard<std::mutex> l(g->m); return g->running; };
    while (running() > 0) {
        if (hs::conc_expired(has, dl)) {
            { std::lock_guard<std::mutex> l(g->m); g->cancelled = true; }
            auto grace = hs::ConcClock::now() + std::chrono::milliseconds(timeout_ms > 200 ? timeout_ms : 200);
            while (running() > 0 && hs::ConcClock::now() < grace) std::this_thread::sleep_for(std::chrono::milliseconds(2));
            return running() > 0 ? -3 : 0;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    return 1;
}
// sleeps `ms`; returns false when the group (or an ancestor) was cancelled first. gid 0 = not cancellable
inline bool hs_b___builtin_conc_sleep(int64_t gid, int64_t ms) {
    auto dl = hs::ConcClock::now() + std::chrono::milliseconds(ms > 0 ? ms : 0);
    while (hs::ConcClock::now() < dl) {
        if (gid > 0 && hs::conc_cancelled(gid)) return false;
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    return !(gid > 0 && hs::conc_cancelled(gid));
}
inline int64_t hs_b___builtin_conc_chan_new(int64_t cap) {
    auto c = std::make_shared<hs::CChan>(); c->cap = cap < 0 ? 0 : cap;
    std::lock_guard<std::mutex> l(hs::conc_reg()); hs::conc_chans().push_back(c); return (int64_t)hs::conc_chans().size();
}
// 1 = sent, 0 = timeout, -1 = closed, -2 = cancelled. cap 0 is a rendezvous: returns once a receiver took the value.
inline int64_t hs_b___builtin_conc_chan_send(int64_t cid, hs::Any v, int64_t gid, int64_t timeout_ms) {
    auto c = hs::conc_chan(cid); if (!c) return -1;
    bool has = timeout_ms >= 0; auto dl = hs::ConcClock::now() + std::chrono::milliseconds(has ? timeout_ms : 0);
    std::unique_lock<std::mutex> lk(c->m);
    size_t room = c->cap > 0 ? (size_t)c->cap : 1;
    int w = hs::conc_wait(lk, c->cv, gid, has, dl, [&]() { return c->closed || c->q.size() < room; });
    if (w != 1) return w;
    if (c->closed) return -1;
    c->q.push_back(v.v); uint64_t seq = ++c->sent; c->cv.notify_all();
    if (c->cap > 0) return 1;
    w = hs::conc_wait(lk, c->cv, gid, has, dl, [&]() { return c->taken >= seq || c->closed; });
    if (w == 1) return c->taken >= seq ? 1 : -1;
    for (auto it = c->q.begin(); it != c->q.end(); ++it) { if (*it == v.v && c->taken < seq) { c->q.erase(it); break; } }   // withdraw
    return w;
}
// 1 = value in conc_chan_value(), 0 = timeout, -1 = closed and drained, -2 = cancelled
inline int64_t hs_b___builtin_conc_chan_recv(int64_t cid, int64_t gid, int64_t timeout_ms) {
    hs::conc_last() = 0;
    auto c = hs::conc_chan(cid); if (!c) return -1;
    bool has = timeout_ms >= 0; auto dl = hs::ConcClock::now() + std::chrono::milliseconds(has ? timeout_ms : 0);
    std::unique_lock<std::mutex> lk(c->m);
    int w = hs::conc_wait(lk, c->cv, gid, has, dl, [&]() { return !c->q.empty() || c->closed; });
    if (w != 1) return w;
    if (c->q.empty()) return -1;
    hs::conc_last() = c->q.front(); c->q.pop_front(); c->taken++; c->cv.notify_all();
    return 1;
}
inline hs::Any hs_b___builtin_conc_chan_value() { return hs::Any((int64_t)hs::conc_last()); }
inline void hs_b___builtin_conc_chan_close(int64_t cid) { auto c = hs::conc_chan(cid); if (c) { std::lock_guard<std::mutex> l(c->m); c->closed = true; c->cv.notify_all(); } }
inline int64_t hs_b___builtin_conc_chan_len(int64_t cid) { auto c = hs::conc_chan(cid); if (!c) return 0; std::lock_guard<std::mutex> l(c->m); return (int64_t)c->q.size(); }
// 0 = nothing yet, 1 = a value is waiting, 2 = closed and empty
inline int64_t hs_b___builtin_conc_chan_ready(int64_t cid) { auto c = hs::conc_chan(cid); if (!c) return 2; std::lock_guard<std::mutex> l(c->m); return !c->q.empty() ? 1 : (c->closed ? 2 : 0); }
#endif
