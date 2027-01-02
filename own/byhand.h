// What small.h needs, and what takes or gives numbers of any size. The rest that is easy is in small.h.
#include <math.h>
INL uint8_t small_float_isnan(double a) { return isnan(a) != 0; }
INL uint8_t small_float_isfinite(double a) { return isfinite(a) != 0; }
INL uint8_t small_float_isinf(double a) { return isinf(a) != 0; }
INL uint8_t small_float32_isnan(float a) { return isnan(a) != 0; }
INL uint8_t small_float32_isfinite(float a) { return isfinite(a) != 0; }
INL uint8_t small_float32_isinf(float a) { return isinf(a) != 0; }
// Lean knows only one that is no number.
INL double small_float_of_bits(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
INL uint64_t small_float_to_bits(double d) { uint64_t u; if (isnan(d)) return 0x7ff8000000000000ull; memcpy(&u, &d, 8); return u; }
INL float small_float32_of_bits(uint32_t u) { float d; memcpy(&d, &u, 4); return d; }
INL uint32_t small_float32_to_bits(float d) { uint32_t u; if (isnan(d)) return 0x7fc00000u; memcpy(&u, &d, 4); return u; }
// In a box, as for who takes any type.
INL V boxd(double d) { uint64_t u; memcpy(&u, &d, 8); return box64(u); }
INL double unboxd(V x) { uint64_t u = unbox64(x); double d; memcpy(&d, &u, 8); return d; }
INL V boxf(float d) { uint32_t u; memcpy(&u, &d, 4); return N(u); }
INL float unboxf(V x) { uint32_t u = (uint32_t)U(x); float d; memcpy(&d, &u, 4); return d; }
FNU V p_Float_toString(double a) { char t[400]; int n = isnan(a) ? sprintf(t, "NaN") : isinf(a) ? sprintf(t, a < 0 ? "-inf" : "inf") : sprintf(t, "%f", a); Buf *b = buffer(n); memcpy(b->d, t, n); b->used = n; return view(b->d, n, b); }
INL V p_Float32_toString(float a) { return p_Float_toString(a); }
// As Lean does it: of a number that is no `int` only the sign counts, and then a nothing has none.
INL int farAway(V b) { if (b & 1) { int64_t n = I(b); return n > INT32_MAX ? 1 : n < INT32_MIN ? -1 : 0; } return ((Bytes *)b)->n ? -1 : 1; }
INL double p_Float_scaleB(double a, V b) { int f = farAway(b); return !f ? scalbn(a, (int)I(b)) : f < 0 || a == 0 ? 0 : a * INFINITY; }
INL float p_Float32_scaleB(float a, V b) { int f = farAway(b); return !f ? scalbnf(a, (int)I(b)) : f < 0 || a == 0 ? 0 : a * INFINITY; }
FNU V p_Float_frExp(double a) { int e = 0; double m = isfinite(a) ? frexp(a, &e) : a; return ctor(0, 2, 0, (V[]){boxd(m), mkI(e)}); }
FNU V p_Float32_frExp(float a) { int e = 0; float m = isfinite(a) ? frexpf(a, &e) : a; return ctor(0, 2, 0, (V[]){boxf(m), mkI(e)}); }
// The lowest bits, as of two's complement.
INL uint64_t lowI(V a) { if (a & 1) return (uint64_t)I(a); uint64_t u = *(const uint64_t *)((Bytes *)a)->d; return ((Bytes *)a)->n ? -u : u; }
#define SIGNED(t, T, S) INL T p_##t##_ofInt(V a) { return (T)lowI(a); } INL T p_##t##_ofNat(V a) { return (T)LOW(a); } INL V p_##t##_toInt(T a) { return mkI((S)a); }
SIGNED(Int8, uint8_t, int8_t) SIGNED(Int16, uint16_t, int16_t) SIGNED(Int32, uint32_t, int32_t) SIGNED(Int64, uint64_t, int64_t) SIGNED(ISize, size_t, int64_t)
INL V p_Int_negSucc(V a) { return p_Int_sub(N(-1), a); }
INL V p_Nat_trailingZeros(V a) { Num x; if (a == N(0)) return a; num(a, &x); int i = 0; while (!x.d[i]) i++; return N(64 * (uint64_t)i + __builtin_ctzll(x.d[i])); }
INL V p_Int_trailingZeros(V a) { return p_Nat_trailingZeros(a); }
#define BITS(t, T, to) INL V p_##t##_toBitVec(T a) { return to(a); }
BITS(UInt8, uint8_t, N) BITS(UInt16, uint16_t, N) BITS(UInt32, uint32_t, N) BITS(UInt64, uint64_t, big) BITS(USize, size_t, big)
INL uint8_t p_UInt8_ofNatLT(V a, V h) { return (uint8_t)LOW(a); }
INL uint16_t p_UInt16_ofNatLT(V a, V h) { return (uint16_t)LOW(a); }
INL uint32_t p_UInt32_ofNatLT(V a, V h) { return (uint32_t)LOW(a); }
INL uint64_t p_UInt64_ofNatLT(V a, V h) { return (uint64_t)LOW(a); }
INL uint8_t p_strictAnd(uint8_t a, uint8_t b) { return a && b; }
INL uint8_t p_strictOr(uint8_t a, uint8_t b) { return a || b; }
INL uint8_t p_UInt8_ofBitVec(V a) { return (uint8_t)LOW(a); }
INL uint16_t p_UInt16_ofBitVec(V a) { return (uint16_t)LOW(a); }
INL uint64_t p_UInt64_ofBitVec(V a) { return LOW(a); }
INL size_t p_USize_ofBitVec(V a) { return LOW(a); }
INL size_t p_USize_ofNat32(V a, V h) { return LOW(a); }
INL uint8_t p_ByteArray_decEq(V a, V b) { return B(a)->size == B(b)->size && !memcmp(B(a)->d, B(b)->d, B(a)->size); }
INL uint8_t p_ByteArray_decidableLT(V a, V b) { return p_String_decidableLT(a, b); }
INL uint8_t p_ByteArray_compare(V a, V b) { return p_String_decidableLT(a, b) ? 0 : p_ByteArray_decEq(a, b) ? 1 : 2; }
INL uint64_t p_ByteArray_hash(V a) { return p_String_hash(a); }
INL size_t p_ByteArray_usize(V a) { return B(a)->size; }
#define p_ByteArray_set(a, i, x, h) p_ByteArray_set_b(a, i, x)
#define p_ByteArray_uset(a, i, x, h) p_ByteArray_set_b(a, N(i), x)
