// Numbers of any size. One below 2^62 is in the word itself. A larger one is bytes like a text: 64 bits each, the lowest first and no zeros at the end, and `n` says whether it is below 0.
// So all that copies or keeps texts serves for them too. The calculations are those of GMP, as in Lean. Included by `own.h`, after `view` and `buffer`.
typedef unsigned long Limb;
extern Limb __gmpn_add(Limb *, const Limb *, long, const Limb *, long), __gmpn_sub(Limb *, const Limb *, long, const Limb *, long), __gmpn_mul(Limb *, const Limb *, long, const Limb *, long),
  __gmpn_lshift(Limb *, const Limb *, long, unsigned), __gmpn_rshift(Limb *, const Limb *, long, unsigned);
extern void __gmpn_tdiv_qr(Limb *, Limb *, long, const Limb *, long, const Limb *, long);
extern size_t __gmpn_get_str(unsigned char *, int, Limb *, long);
#define LIM ((uint64_t)1 << 62)
#define I(v) ((int64_t)(v) >> 1)
typedef struct { int neg; long n; const Limb *d; Limb one; } Num;
// `x` must stay where it is: a small number is in there.
INL void num(V v, Num *x) { if (v & 1) { int64_t i = I(v); x->neg = i < 0; x->one = i < 0 ? -i : i; x->n = i != 0; x->d = &x->one; } else { Bytes *b = (Bytes *)v; x->neg = b->n; x->n = b->size / 8; x->d = (const Limb *)b->d; } }
// The number that the first `n` of `b` say. Each number has one form only, so that two are the same if their bytes are.
FNU V made(Buf *b, long n, int neg) {
  Limb *d = (Limb *)b->d; while (n && !d[n - 1]) n--; if (!n) return N(0);
  if (n == 1 && (d[0] < LIM || (neg && d[0] == LIM))) return neg ? ((V)-(int64_t)d[0] << 1) | 1 : N(d[0]);
  b->used = b->cap; V v = view(b->d, 8 * n, 0); ((Bytes *)v)->n = neg; return v;
}
INL Buf *limbs(long n) { return buffer(8 * (size_t)n); }
FNU __attribute__((noinline)) V wide(uint64_t n, int neg) { Buf *b = limbs(1); ((Limb *)b->d)[0] = n; return made(b, 1, neg); }
INL V big(uint64_t n) { return __builtin_expect(n < LIM, 1) ? N(n) : wide(n, 0); }
INL V mkI(int64_t n) { return __builtin_expect(n < (int64_t)LIM && n >= -(int64_t)LIM, 1) ? ((V)n << 1) | 1 : wide(n < 0 ? -(uint64_t)n : n, n < 0); }
// For what has an end: the largest there is, if the number does not fit. And the number modulo 2^64.
INL uint64_t SAT(V v) { return v & 1 ? U(v) : UINT64_MAX; }
INL uint64_t LOW(V v) { return v & 1 ? U(v) : *(const uint64_t *)((Bytes *)v)->d; }
FNU int cmpLimbs(const Limb *a, long n, const Limb *b, long m) { if (n != m) return n < m ? -1 : 1; while (n--) if (a[n] != b[n]) return a[n] < b[n] ? -1 : 1; return 0; }
FNU __attribute__((noinline)) int cmpNum(V v, V w) { Num a, b; num(v, &a); num(w, &b); if (a.neg != b.neg) return a.neg ? -1 : 1; int c = cmpLimbs(a.d, a.n, b.d, b.n); return a.neg ? -c : c; }
// a + b, or a - b.
FNU __attribute__((noinline)) V sum(V v, V w, int minus) {
  Num p, q; num(v, &p); num(w, &q); Num *a = &p, *b = &q; int neg = a->neg, other = b->neg ^ minus; if (!b->n) return v;
  if (neg == other) { if (a->n < b->n) { a = &q; b = &p; } Buf *o = limbs(a->n + 1); Limb *d = (Limb *)o->d; if (b->n) d[a->n] = __gmpn_add(d, a->d, a->n, b->d, b->n); else { memcpy(d, a->d, 8 * a->n); d[a->n] = 0; } return made(o, a->n + 1, neg); }
  int c = cmpLimbs(a->d, a->n, b->d, b->n); if (!c) return N(0); if (c < 0) { a = &q; b = &p; neg = other; }
  Buf *o = limbs(a->n); if (b->n) __gmpn_sub((Limb *)o->d, a->d, a->n, b->d, b->n); else memcpy(o->d, a->d, 8 * a->n); return made(o, a->n, neg);
}
FNU __attribute__((noinline)) V product(V v, V w) {
  Num p, q; num(v, &p); num(w, &q); Num *a = &p, *b = &q; if (!a->n || !b->n) return N(0); if (a->n < b->n) { a = &q; b = &p; }
  Buf *o = limbs(a->n + b->n); __gmpn_mul((Limb *)o->d, a->d, a->n, b->d, b->n); return made(o, a->n + b->n, a->neg ^ b->neg);
}
// Towards 0. `b` is not 0. What is left has the sign of `a`.
FNU __attribute__((noinline)) V quotient(V v, V w, V *left) {
  Num a, b; num(v, &a); num(w, &b); if (cmpLimbs(a.d, a.n, b.d, b.n) < 0) { if (left) *left = v; return N(0); }
  Buf *o = limbs(a.n - b.n + 1), *r = limbs(b.n); __gmpn_tdiv_qr((Limb *)o->d, (Limb *)r->d, 0, a.d, a.n, b.d, b.n); if (left) *left = made(r, b.n, a.neg); return made(o, a.n - b.n + 1, a.neg ^ b.neg);
}

INL V p_Nat_add(V a, V b) { return __builtin_expect(a & b & 1, 1) ? big(U(a) + U(b)) : sum(a, b, 0); }
INL V p_Nat_sub(V a, V b) { if (__builtin_expect(a & b & 1, 1)) return a > b ? a - b + 1 : N(0); return cmpNum(a, b) <= 0 ? N(0) : sum(a, b, 1); }
INL V p_Nat_mul(V a, V b) { uint64_t r; return __builtin_expect(a & b & 1, 1) && !__builtin_mul_overflow(U(a), U(b), &r) ? big(r) : product(a, b); }
INL V p_Nat_div(V a, V b) { if (b == N(0)) return b; return __builtin_expect(a & b & 1, 1) ? N(U(a) / U(b)) : quotient(a, b, 0); }
#define p_Nat_divExact(a, b, h) p_Nat_div(a, b)
INL V p_Nat_mod(V a, V b) { if (b == N(0)) return a; if (__builtin_expect(a & b & 1, 1)) return N(U(a) % U(b)); V r; quotient(a, b, &r); return r; }
#define p_Nat_modCore p_Nat_mod
INL V p_Nat_pred(V a) { return p_Nat_sub(a, N(1)); }
FNU V p_Nat_gcd(V a, V b) { while (b != N(0)) { V r = p_Nat_mod(a, b); a = b; b = r; } return a; }
FNU V p_Nat_pow(V a, V b) {
  if (b == N(0)) return N(1); if (a == N(0) || a == N(1)) return a; if (!(b & 1) || U(b) >> 32) stop("a power that no memory can hold");
  V r = N(1); for (uint64_t i = U(b);;) { if (i & 1) r = p_Nat_mul(r, a); if (!(i >>= 1)) return r; a = p_Nat_mul(a, a); }
}
INL uint8_t sameNum(V a, V b) { if (a == b) return 1; if ((a | b) & 1) return 0; Bytes *x = (Bytes *)a, *y = (Bytes *)b; return x->n == y->n && x->size == y->size && !memcmp(x->d, y->d, x->size); }
INL uint8_t p_Nat_decEq(V a, V b) { return sameNum(a, b); }
#define p_Nat_beq p_Nat_decEq
INL uint8_t p_Nat_decLt(V a, V b) { return __builtin_expect(a & b & 1, 1) ? a < b : cmpNum(a, b) < 0; }
INL uint8_t p_Nat_decLe(V a, V b) { return __builtin_expect(a & b & 1, 1) ? a <= b : cmpNum(a, b) <= 0; }
#define p_Nat_ble p_Nat_decLe
FNU V p_Nat_shiftLeft(V a, V b) {
  if (a == N(0)) return a; if (!(b & 1) || U(b) >> 38) stop("a shift that no memory can hold"); Num x; num(a, &x); uint64_t k = U(b) / 64; unsigned s = U(b) % 64;
  Buf *o = limbs(x.n + k + 1); Limb *d = (Limb *)o->d; memset(d, 0, 8 * k); if (s) d[k + x.n] = __gmpn_lshift(d + k, x.d, x.n, s); else { memcpy(d + k, x.d, 8 * x.n); d[k + x.n] = 0; } return made(o, x.n + k + 1, 0);
}
FNU __attribute__((noinline)) V shiftedRight(V a, V b) {
  Num x; num(a, &x); if (!(b & 1) || U(b) / 64 >= (uint64_t)x.n) return N(0); uint64_t k = U(b) / 64; unsigned s = U(b) % 64;
  Buf *o = limbs(x.n - k); if (s) __gmpn_rshift((Limb *)o->d, x.d + k, x.n - k, s); else memcpy(o->d, x.d + k, 8 * (x.n - k)); return made(o, x.n - k, 0);
}
INL V p_Nat_shiftRight(V a, V b) { return __builtin_expect(a & b & 1, 1) ? (U(b) > 63 ? N(0) : N(U(a) >> U(b))) : shiftedRight(a, b); }
FNU __attribute__((noinline)) V bits(V v, V w, int op) {
  Num p, q; num(v, &p); num(w, &q); Num *a = &p, *b = &q; if (a->n < b->n) { a = &q; b = &p; } Buf *o = limbs(a->n); Limb *d = (Limb *)o->d;
  for (long i = 0; i < a->n; i++) { Limb x = a->d[i], y = i < b->n ? b->d[i] : 0; d[i] = op == 0 ? x & y : op == 1 ? x | y : x ^ y; } return made(o, a->n, 0);
}
INL V p_Nat_land(V a, V b) { return __builtin_expect(a & b & 1, 1) ? a & b : bits(a, b, 0); }
INL V p_Nat_lor(V a, V b) { return __builtin_expect(a & b & 1, 1) ? a | b : bits(a, b, 1); }
INL V p_Nat_xor(V a, V b) { return __builtin_expect(a & b & 1, 1) ? (a ^ b) | 1 : bits(a, b, 2); }
INL V p_Nat_log2(V a) { if (a == N(0)) return a; Num x; num(a, &x); return N(64 * (uint64_t)x.n - 1 - __builtin_clzll(x.d[x.n - 1])); }
FNU V p_USize_repr(size_t n) { uint8_t d[20]; int i = 20; do d[--i] = '0' + n % 10; while (n /= 10); Buf *b = buffer(24); memcpy(b->d, d + i, 20 - i); b->used = 20 - i; return view(b->d, 20 - i, b); }
FNU V p_Nat_repr(V a) {
  if (a & 1) return p_USize_repr(U(a)); Num x; num(a, &x); Limb *t = malloc(8 * (x.n + 1)); if (!t) stop("no memory"); memcpy(t, x.d, 8 * x.n);   // It is written over.
  Buf *b = buffer(20 * x.n + 2); size_t n = __gmpn_get_str(b->d, 10, t, x.n), z = 0; free(t); while (z + 1 < n && !b->d[z]) z++; for (size_t i = z; i < n; i++) b->d[i] += '0'; b->used = n; return view(b->d + z, n - z, b);
}
#define p_Nat_reprFast p_Nat_repr

INL V p_Int_ofNat(V a) { return a; }
INL V p_Int_add(V a, V b) { return __builtin_expect(a & b & 1, 1) ? mkI(I(a) + I(b)) : sum(a, b, 0); }
INL V p_Int_sub(V a, V b) { return __builtin_expect(a & b & 1, 1) ? mkI(I(a) - I(b)) : sum(a, b, 1); }
INL V p_Int_mul(V a, V b) { int64_t r; return __builtin_expect(a & b & 1, 1) && !__builtin_mul_overflow(I(a), I(b), &r) ? mkI(r) : product(a, b); }
INL V p_Int_neg(V a) { return a & 1 ? mkI(-I(a)) : sum(N(0), a, 1); }
INL V p_Int_natAbs(V a) { if (a & 1) { int64_t n = I(a); return big(n < 0 ? -n : n); } return ((Bytes *)a)->n ? sum(N(0), a, 1) : a; }
INL V p_Int_tdiv(V a, V b) { if (b == N(0)) return b; return __builtin_expect(a & b & 1, 1) ? mkI(I(a) / I(b)) : quotient(a, b, 0); }
#define p_Int_divExact(a, b, h) p_Int_tdiv(a, b)
INL V p_Int_tmod(V a, V b) { if (b == N(0)) return a; if (__builtin_expect(a & b & 1, 1)) return mkI(I(a) % I(b)); V r; quotient(a, b, &r); return r; }
INL uint8_t p_Int_decEq(V a, V b) { return sameNum(a, b); }
INL uint8_t p_Int_decLt(V a, V b) { return __builtin_expect(a & b & 1, 1) ? I(a) < I(b) : cmpNum(a, b) < 0; }
INL uint8_t p_Int_decLe(V a, V b) { return __builtin_expect(a & b & 1, 1) ? I(a) <= I(b) : cmpNum(a, b) <= 0; }
INL uint8_t p_Int_decNonneg(V a) { return a & 1 ? I(a) >= 0 : !((Bytes *)a)->n; }
// What is left is never below 0.
INL V p_Int_emod(V a, V b) { V r = p_Int_tmod(a, b); return p_Int_decNonneg(r) ? r : p_Int_add(r, p_Int_natAbs(b)); }
INL V p_Int_ediv(V a, V b) { if (b == N(0)) return b; V r, q; if (a & b & 1) { q = mkI(I(a) / I(b)); r = mkI(I(a) % I(b)); } else q = quotient(a, b, &r); return p_Int_decNonneg(r) ? q : p_Int_decNonneg(b) ? p_Int_sub(q, N(1)) : p_Int_add(q, N(1)); }
