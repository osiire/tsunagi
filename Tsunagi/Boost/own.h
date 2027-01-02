#define _GNU_SOURCE
// What the generated code stands on. Nothing is counted and nothing is given back one by one: a request takes from a region, and all of it is free again with the next one.
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
// With one thread none of what follows here costs anything.
#ifndef THREADS
#define THREADS 1
#endif
#if THREADS > 1
#include <pthread.h>
#define OWN __thread
#define LOOK(x) __atomic_load_n(&(x), __ATOMIC_ACQUIRE)
#define TELL(x, v) __atomic_store_n(&(x), v, __ATOMIC_RELEASE)
#define COUNTED(x, k) __atomic_fetch_add(&(x), k, __ATOMIC_RELAXED)
#else
#define OWN
#define LOOK(x) (x)
#define TELL(x, v) ((x) = (v))
#define COUNTED(x, k) ((x) += (k))
#endif
typedef uint64_t V;                       // a small number (n << 1 | 1), or where something lies
typedef struct { uint32_t tag; uint16_t n, extra; V f[]; } Obj;
typedef struct { uint64_t cap, used; uint8_t d[]; } Buf;
enum { TEXT = 0xF1, LIST = 0xF2, FUN = 0xF3, WORD = 0xF4 };
typedef struct { uint32_t tag, n; uint64_t size; uint8_t *d; Buf *b; } Bytes;   // a view: nobody can change what it sees
typedef struct { uint64_t cap, used; V d[]; } VBuf;
typedef struct { uint32_t tag, n; uint64_t size; V *d; VBuf *b; } Arr;
typedef V (*Fn)(const V *);
typedef struct { uint32_t tag, have; uint32_t arity, _; Fn f; V a[]; } Clo;
#define INL static inline __attribute__((always_inline, unused))
#define FNU static __attribute__((unused))
#define E ((V)1)
#define N(n) (((V)(n) << 1) | 1)
#define U(v) ((v) >> 1)
#define FIELD(x, i) (((Obj *)(x))->f[i])
#define SCALAR(t, x, n, o) (*(t *)((uint8_t *)&((Obj *)(x))->f[n] + (o)))
INL uint32_t tagV(V x) { return x & 1 ? (uint32_t)(x >> 1) : ((Obj *)x)->tag; }
INL uint32_t tag8(uint8_t x) { return x; }
#define TAG(x) _Generic((x), V: tagV, default: tag8)(x)
FNU __attribute__((noreturn, cold)) void stop(const char *why) { fprintf(stderr, "own: %s\n", why); abort(); }

/* The region. */
typedef struct Chunk { struct Chunk *next; size_t size, before, live; uint8_t d[]; } Chunk;   // before: how much lies before it. live: see `tidy`
#ifndef CHUNK
#define CHUNK ((size_t)1 << 20)
#endif
typedef struct { uint8_t *at, *end; Chunk *first, *now; size_t all; } Region;
static OWN Region here; static Region forever; static uint64_t chunks;
#if defined __SANITIZE_ADDRESS__
// Here the sanitizer has to see what is used after it was given back.
FNU Chunk *chunk(size_t n) { size_t s = n > CHUNK ? n : CHUNK; Chunk *c = malloc(sizeof *c + s); if (!c) stop("no memory"); c->next = 0; c->size = s; c->before = c->live = 0; COUNTED(chunks, 1); return c; }
FNU void giveBack(Chunk *c) { free(c); }
#define lyingAll 0
#define clearOut()
#else
// Chunks come from Linux itself. `malloc` would take them so too, but only until the first one is given back: then it keeps all of this size, in a place of its own for each thread.
// A few that nobody uses lie here for whichever thread needs one next, as new ones cost Linux time. When all have rested for a moment, these go too.
#ifndef SPARE_MOST
#define SPARE_MOST ((size_t)8 << 20)
#endif
static Chunk *lying; static size_t lyingAll;
#if THREADS > 1
static pthread_mutex_t lyingLock = PTHREAD_MUTEX_INITIALIZER;
#define LYING pthread_mutex_lock(&lyingLock);
#define LYING_END pthread_mutex_unlock(&lyingLock);
#else
#define LYING
#define LYING_END
#endif
FNU Chunk *chunk(size_t n) {
  size_t s = sizeof(Chunk) + n; if (s < CHUNK) s = CHUNK; s = (s + 4095) & ~(size_t)4095; if (s < n) stop("no memory"); Chunk *c = 0;
  LYING for (Chunk **p = &lying; *p; p = &(*p)->next) { size_t k = (*p)->size + sizeof(Chunk); if (k >= s && k <= 2 * s) { c = *p; *p = c->next; lyingAll -= k; break; } } LYING_END
  if (!c) { c = mmap(0, s, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); if (c == MAP_FAILED) stop("no memory"); c->size = s - sizeof *c; }
  c->next = 0; c->before = c->live = 0; COUNTED(chunks, 1); return c;
}
FNU void giveBack(Chunk *c) {
  size_t k = c->size + sizeof *c;
  LYING if (lyingAll + k <= SPARE_MOST) { c->next = lying; lying = c; lyingAll += k; c = 0; } LYING_END
  if (c) munmap(c, k);
}
FNU void clearOut(void) { LYING Chunk *c = lying; lying = 0; lyingAll = 0; LYING_END while (c) { Chunk *n = c->next; munmap(c, c->size + sizeof *c); c = n; } }
#endif
FNU __attribute__((noinline, cold)) void *more(Region *r, size_t n) {
  Chunk *c = r->now ? r->now->next : r->first;
  if (!c || c->size < n) { Chunk *k = chunk(n); k->next = c; r->all += k->size;
#ifdef TURN_MOST
    if (r->all > TURN_MOST) stop("one turn takes too much memory");
#endif
    if (r->now) r->now->next = k; else r->first = k; c = k; }
  c->before = r->now ? r->now->before + r->now->size : 0; c->live = 0;
  r->now = c; r->at = c->d + n; r->end = c->d + c->size; return c->d;
}
INL void *get(size_t n) { n = (n + 7) & ~(size_t)7; uint8_t *p = here.at; if (__builtin_expect((size_t)(here.end - p) < n, 0)) return more(&here, n); here.at = p + n; return p; }
// Who needed much gives it back afterwards, or each thread would keep the most that it ever needed. The first one goes too if it is a large one.
#ifndef KEEP
#define KEEP ((size_t)2 << 20)
#endif
FNU __attribute__((noinline, cold)) void shrink(void) { Chunk *c = here.first; for (Chunk *k = c->next; k;) { Chunk *n = k->next; giveBack(k); k = n; } if (c->size > KEEP) { giveBack(c); here.first = c = chunk(0); } c->next = 0; here.all = c->size; }
INL void again(void) { if (here.first) { if (__builtin_expect(here.all > KEEP, 0)) shrink(); Chunk *c = here.first; here.now = c; here.at = c->d; here.end = c->d + c->size; } }
// What is worked out once stays. These may be inside of each other. Who needs one that another thread is at waits for it.
static OWN int staying; static OWN Region kept; static uint8_t *forever0;
#if THREADS > 1
static pthread_mutex_t once; static __attribute__((constructor)) void onceBegin(void) { pthread_mutexattr_t a; pthread_mutexattr_init(&a); pthread_mutexattr_settype(&a, PTHREAD_MUTEX_RECURSIVE); pthread_mutex_init(&once, &a); }
#define ONCE pthread_mutex_lock(&once);
#define ONCE_END pthread_mutex_unlock(&once);
#else
#define ONCE
#define ONCE_END
#endif
FNU void *stay(void) { ONCE if (!forever0) { size_t n = (size_t)1 << 32; Chunk *c = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (c == MAP_FAILED) stop("no memory"); c->size = n - sizeof *c; forever.first = forever.now = c; forever0 = forever.at = c->d; forever.end = c->d + c->size; }
  if (!staying++) { kept = here; here = forever; } return 0; }
FNU void leave(void *o) { if (!--staying) { forever = here; here = kept; } ONCE_END }

/* What the cells own. Each has a place of its own, and all of them lie side by side, so that one look at an address says whose it is. */
#define SPACE ((size_t)1 << 36)
static uint8_t *cells0; static size_t cellsSize; static OWN uint64_t touched; static OWN V **slots; static OWN size_t nslots, mslots;
INL int inCells(const void *p) { return (size_t)((const uint8_t *)p - cells0) < cellsSize; }
#define WHOSE(p) ((size_t)((const uint8_t *)(p) - cells0) / SPACE)
// Cells that some function uses together are a group, and each group has one lock. So a function needs one only.
static uint8_t groupOf[64]; static OWN int locked;   // 0, or 1 + the group whose lock this thread has
#if THREADS > 1
// What others may see too is written behind only by who has its lock.
INL int mayGrow(const void *b) { return inCells(b) ? locked == 1 + groupOf[WHOSE(b)] : (size_t)((const uint8_t *)b - forever0) < ((size_t)1 << 32) ? staying : 1; }
#else
#define mayGrow(b) 1
#endif
// Something was written in there. What it points to may lie in the region, and has to move when the function is done.
FNU __attribute__((noinline)) void wroteCell(V *s) {
#if defined CHECK && THREADS > 1
  if (locked != 1 + groupOf[WHOSE(s)]) stop("a cell was changed without its lock");
#endif
  touched |= 1ull << (WHOSE(s) & 63); if (*s & 1) return; if (nslots == mslots) { mslots = mslots ? 2 * mslots : 64; slots = realloc(slots, mslots * sizeof *slots); if (!slots) stop("no memory"); } slots[nslots++] = s; }
INL void wrote(V *s) { if (__builtin_expect(inCells(s), 0)) wroteCell(s); }

INL V ctor(uint32_t tag, uint32_t n, uint32_t extra, const V *a) { Obj *o = get(8 + 8 * n + extra); o->tag = tag; o->n = n; o->extra = extra; for (uint32_t i = 0; i < n; i++) o->f[i] = a[i]; return (V)o; }
INL V box64(uint64_t x) { Obj *o = get(16); o->tag = WORD; o->n = 0; o->extra = 8; o->f[0] = x; return (V)o; }
INL uint64_t unbox64(V x) { return ((Obj *)x)->f[0]; }
FNU V pap(Fn f, uint32_t arity, uint32_t n, const V *a) { Clo *c = get(sizeof *c + 8 * n); c->tag = FUN; c->arity = arity; c->have = n; c->f = f; for (uint32_t i = 0; i < n; i++) c->a[i] = a[i]; return (V)c; }
FNU V app(V g, uint32_t n, const V *a);
// A long `do` block becomes functions with dozens of inputs, each value that is used later is one. They are rare, so the others have a place of a fixed size.
FNU __attribute__((noinline)) V appWide(Clo *c, uint32_t n, const V *a) {
  uint32_t k = c->have, t = c->arity - k; V l[c->arity]; memcpy(l, c->a, 8 * k); memcpy(l + k, a, 8 * t);
  V r = c->f(l); return t < n ? app(r, n - t, a + t) : r;
}
FNU V app(V g, uint32_t n, const V *a) {
  Clo *c = (Clo *)g; uint32_t k = c->have; V l[16];
  if (k + n < c->arity) { Clo *o = get(sizeof *o + 8 * (k + n)); *o = *c; memcpy(o->a, c->a, 8 * k); memcpy(o->a + k, a, 8 * n); o->have = k + n; return (V)o; }
  if (__builtin_expect(c->arity > 16, 0)) return appWide(c, n, a);
  uint32_t t = c->arity - k; for (uint32_t i = 0; i < k; i++) l[i] = c->a[i]; for (uint32_t i = 0; i < t; i++) l[k + i] = a[i];
  V r = c->f(l); return t < n ? app(r, n - t, a + t) : r;
}

INL V view(uint8_t *d, uint64_t n, Buf *b) { Bytes *o = get(sizeof *o); o->tag = TEXT; o->size = n; o->d = d; o->b = b; return (V)o; }
FNU Buf *buffer(uint64_t cap) { Buf *b = get(sizeof *b + cap); b->cap = cap; b->used = 0; return b; }
#include "num.h"
INL uint32_t p_UInt32_add(uint32_t a, uint32_t b) { return a + b; }
INL uint32_t p_UInt32_sub(uint32_t a, uint32_t b) { return a - b; }
INL uint8_t p_UInt32_decLt(uint32_t a, uint32_t b) { return a < b; }
INL uint8_t p_UInt64_decEq(uint64_t a, uint64_t b) { return a == b; }
INL uint8_t p_UInt64_decLt(uint64_t a, uint64_t b) { return a < b; }
INL uint8_t p_UInt64_decLe(uint64_t a, uint64_t b) { return a <= b; }
INL uint64_t p_UInt64_shiftRight(uint64_t a, uint64_t b) { return a >> (b & 63); }
INL uint32_t p_UInt64_toUInt32(uint64_t a) { return (uint32_t)a; }
INL uint8_t p_UInt32_decEq(uint32_t a, uint32_t b) { return a == b; }
INL uint8_t p_UInt32_decLe(uint32_t a, uint32_t b) { return a <= b; }
INL uint32_t p_UInt32_ofBitVec(V a) { return (uint32_t)U(a); }
INL V p_UInt32_toNat(uint32_t a) { return N(a); }
INL uint8_t p_UInt8_decEq(uint8_t a, uint8_t b) { return a == b; }
INL uint8_t p_UInt16_decEq(uint16_t a, uint16_t b) { return a == b; }
INL uint8_t p_UInt8_decLe(uint8_t a, uint8_t b) { return a <= b; }
INL uint8_t p_UInt8_land(uint8_t a, uint8_t b) { return a & b; }
INL V p_UInt8_toNat(uint8_t a) { return N(a); }
INL size_t p_USize_ofNat(V a) { return LOW(a); }
INL size_t p_USize_ofNatLT(V a, V h) { return LOW(a); }
INL uint32_t p_Char_ofNatAux(V a, V h) { return (uint32_t)U(a); }
INL V p_System_Platform_getNumBits(V u) { return N(64); }
FNU V p_panicCore(V t, V d, V s) { Bytes *b = (Bytes *)s; fprintf(stderr, "%.*s\n", (int)b->size, b->d); return d; }

/* Bytes and texts are the same: a text is bytes that are valid UTF-8. */
#define B(v) ((Bytes *)(v))
// Behind `o`. If `o` ends where its buffer is used up, nobody else can see what is behind, so it is written there.
INL V behind(Bytes *o, const uint8_t *d, uint64_t n) {
  Buf *b = o->b; uint64_t s = o->size;
  if (b && mayGrow(b) && o->d + s == b->d + b->used && b->cap - b->used >= n) { memcpy(b->d + b->used, d, n); b->used += n; return view(o->d, s + n, b); }
  b = buffer(s + n < 48 ? 96 : 2 * (s + n)); memcpy(b->d, o->d, s); memcpy(b->d + s, d, n); b->used = s + n; return view(b->d, s + n, b);
}
INL V p_String_append(V a, V b) { return B(b)->size ? behind(B(a), B(b)->d, B(b)->size) : a; }
#define p_String_Internal_append p_String_append
INL uint8_t p_ByteArray_beq(V a, V b) { return B(a)->size == B(b)->size && !memcmp(B(a)->d, B(b)->d, B(a)->size); }
#define p_String_decEq p_ByteArray_beq
INL V p_ByteArray_size(V a) { return N(B(a)->size); }
#define p_String_utf8ByteSize p_ByteArray_size
INL uint8_t p_ByteArray_get(V a, V i, V h) { return B(a)->d[U(i)]; }
#define p_String_getUTF8Byte p_ByteArray_get
INL uint8_t p_ByteArray_get_b(V a, V i) { return U(i) < B(a)->size ? B(a)->d[U(i)] : 0; }
INL V p_ByteArray_emptyWithCapacity(V n) { uint64_t c = U(n) < 65536 ? U(n) : 65536; if (!c) return view((uint8_t *)"", 0, 0); Buf *b = buffer(c); return view(b->d, 0, b); }
// `n` bytes of `a` from `i` on take the place of what is in `to` from `o` on.
FNU V p_ByteArray_copySlice(V a, V i, V to, V o, V n, uint8_t exact) {
  Bytes *s = B(a), *t = B(to); uint64_t from = U(i), at = U(o), len = U(n);
  if (from >= s->size) return to; if (len > s->size - from) len = s->size - from; if (at > t->size) at = t->size;
  if (at == 0 && len >= t->size) return view(s->d + from, len, s->b);   // All of it is from `a`: a view is enough.
  if (at == t->size) return behind(t, s->d + from, len);
  uint64_t all = at + len > t->size ? at + len : t->size; Buf *b = buffer(all); memcpy(b->d, t->d, t->size); memcpy(b->d + at, s->d + from, len); b->used = all; return view(b->d, all, b);
}
FNU uint8_t p_ByteArray_validateUTF8(V a) {
  const uint8_t *p = B(a)->d, *e = p + B(a)->size;
  while (p < e) {
    uint64_t x; if (e - p >= 8 && (memcpy(&x, p, 8), !(x & 0x8080808080808080ull))) { p += 8; continue; }
    uint8_t c = *p; if (c < 0x80) { p++; continue; }
#define C(i) ((p[i] & 0xC0) == 0x80)
    if (c >= 0xC2 && c < 0xE0) { if (e - p < 2 || !C(1)) return 0; p += 2; }
    else if (c >= 0xE0 && c < 0xF0) { if (e - p < 3 || !C(1) || !C(2) || (c == 0xE0 && p[1] < 0xA0) || (c == 0xED && p[1] >= 0xA0)) return 0; p += 3; }
    else if (c >= 0xF0 && c < 0xF5) { if (e - p < 4 || !C(1) || !C(2) || !C(3) || (c == 0xF0 && p[1] < 0x90) || (c == 0xF4 && p[1] >= 0x90)) return 0; p += 4; }
    else return 0;
  }
  return 1;
}
INL V p_String_ofByteArray(V a, V h) { return a; }
INL V p_String_toByteArray(V a) { return a; }
INL uint32_t charAt(const uint8_t *p, int *n) {
  uint8_t c = *p; if (c < 0x80) { *n = 1; return c; } if (c < 0xE0) { *n = 2; return (c & 31) << 6 | (p[1] & 63); }
  if (c < 0xF0) { *n = 3; return (c & 15) << 12 | (p[1] & 63) << 6 | (p[2] & 63); } *n = 4; return (c & 7) << 18 | (p[1] & 63) << 12 | (p[2] & 63) << 6 | (p[3] & 63);
}
INL int putChar(uint8_t *p, uint32_t c) {
  if (c < 0x80) { p[0] = c; return 1; } if (c < 0x800) { p[0] = 0xC0 | c >> 6; p[1] = 0x80 | (c & 63); return 2; }
  if (c < 0x10000) { p[0] = 0xE0 | c >> 12; p[1] = 0x80 | (c >> 6 & 63); p[2] = 0x80 | (c & 63); return 3; }
  p[0] = 0xF0 | c >> 18; p[1] = 0x80 | (c >> 12 & 63); p[2] = 0x80 | (c >> 6 & 63); p[3] = 0x80 | (c & 63); return 4;
}
INL V p_String_push(V s, uint32_t c) { uint8_t d[4]; int n = putChar(d, c); return behind(B(s), d, n); }
INL uint8_t p_String_Internal_isEmpty(V s) { return !B(s)->size; }
FNU V p_String_Internal_foldl(V f, V x, V s) { Bytes *b = B(s); int n; for (uint64_t i = 0; i < b->size; i += n) { uint32_t c = charAt(b->d + i, &n); x = app(f, 2, (V[]){ x, N(c) }); } return x; }
INL uint32_t p_String_decodeChar(V s, V i, V h) { int n; return charAt(B(s)->d + U(i), &n); }
// A place that is inside, and where a character begins.
INL int inside(V s, V i) { return U(i) < B(s)->size && (B(s)->d[U(i)] & 0xC0) != 0x80; }
INL uint32_t p_String_Pos_Raw_get(V s, V i) { int n; return inside(s, i) ? charAt(B(s)->d + U(i), &n) : 'A'; }
INL V p_String_Pos_Raw_next(V s, V i) { int n = 1; if (inside(s, i)) charAt(B(s)->d + U(i), &n); return p_Nat_add(i, N(n)); }
INL V p_String_Pos_next(V s, V i, V h) { int n; charAt(B(s)->d + U(i), &n); return N(U(i) + n); }
INL uint8_t p_String_Pos_Raw_atEnd(V s, V i) { return U(i) >= B(s)->size; }
INL V p_String_extract(V s, V i, V j) { return U(i) < U(j) ? view(B(s)->d + U(i), U(j) - U(i), B(s)->b) : view((uint8_t *)"", 0, 0); }
FNU V p_String_Pos_Raw_extract(V s, V i, V j) { uint64_t n = B(s)->size, a = U(i), b = U(j); if (a >= b || a >= n || !inside(s, i)) return view((uint8_t *)"", 0, 0); if (b > n || (b < n && !inside(s, j))) b = n; return view(B(s)->d + a, b - a, B(s)->b); }
FNU V p_String_Pos_set(V s, V i, uint32_t c, V h) {
  Bytes *o = B(s); uint64_t at = U(i); int n; charAt(o->d + at, &n); uint8_t d[4]; int k = putChar(d, c);
  Buf *b = buffer(o->size - n + k); memcpy(b->d, o->d, at); memcpy(b->d + at, d, k); memcpy(b->d + at + k, o->d + at + n, o->size - at - n); b->used = b->cap; return view(b->d, b->used, b);
}
// A text that a loop has for itself is changed in its place. `ownText`: nobody else has what comes out.
FNU V ownText(V s) { Bytes *o = B(s); Buf *b = buffer(o->size); memcpy(b->d, o->d, o->size); b->used = o->size; return view(b->d, o->size, b); }
FNU V p_String_Pos_set_own(V s, V i, uint32_t c, V h) {
  Bytes *o = B(s); uint8_t d[4]; int n; uint64_t at = U(i); charAt(o->d + at, &n); int k = putChar(d, c);
  if (k != n) return ownText(p_String_Pos_set(s, i, c, h));
  memcpy(o->d + at, d, k); return s;
}
FNU V p_ByteArray_set_b_own(V a, V i, uint8_t x) { if (SAT(i) < B(a)->size) B(a)->d[SAT(i)] = x; return a; }
FNU V p_String_length(V s) { uint64_t n = 0; for (uint64_t i = 0; i < B(s)->size; i++) n += (B(s)->d[i] & 0xC0) != 0x80; return N(n); }
FNU V p_String_ofList(V l) { Buf *b = buffer(64); Bytes o = { TEXT, 0, 0, b->d, b }; for (; !(l & 1); l = FIELD(l, 1)) { uint8_t d[4]; int n = putChar(d, (uint32_t)U(FIELD(l, 0))); o = *B(behind(&o, d, n)); } return view(o.d, o.size, o.b); }
INL uint8_t p_String_Slice_Pattern_Internal_memcmpStr(V a, V b, V i, V j, V n, V h, V k) { return !memcmp(B(a)->d + U(i), B(b)->d + U(j), U(n)); }

/* Arrays, in the same way. */
#ifdef CHECK
// To find mistakes in who owns what: what was changed in its place is dead, and who looks at it is stopped.
enum { DEAD = 0xF5 };
INL Arr *live(V v) { Arr *a = (Arr *)v; if (a->tag != LIST) { fprintf(stderr, "own: an array was used after it was handed over\n"); abort(); } return a; }
#define A(v) live(v)
#else
#define A(v) ((Arr *)(v))
#endif
INL V arr(V *d, uint64_t n, VBuf *b) { Arr *o = get(sizeof *o); o->tag = LIST; o->size = n; o->d = d; o->b = b; return (V)o; }
FNU VBuf *vbuffer(uint64_t cap) { VBuf *b = get(sizeof *b + 8 * cap); b->cap = cap; b->used = 0; return b; }
INL V p_Array_mkEmpty(V t, V n) { uint64_t c = U(n) < 4096 ? U(n) : 4096; if (c < 4) c = 4; VBuf *b = vbuffer(c); return arr(b->d, 0, b); }
INL V p_Array_size(V t, V a) { return N(A(a)->size); }
INL V p_Array_getInternal(V t, V a, V i, V h) { return A(a)->d[U(i)]; }
INL V p_Array_push(V t, V a, V x) {
  Arr *o = A(a); VBuf *b = o->b; uint64_t s = o->size;
  if (b && mayGrow(b) && o->d + s == b->d + b->used && b->used < b->cap) { b->d[b->used] = x; wrote(&b->d[b->used++]); return arr(o->d, s + 1, b); }
  b = vbuffer(s < 4 ? 8 : 2 * s + 2); memcpy(b->d, o->d, 8 * s); b->d[s] = x; b->used = s + 1; return arr(b->d, s + 1, b);
}
INL V p_Array_pop(V t, V a) { return A(a)->size ? arr(A(a)->d, A(a)->size - 1, A(a)->b) : a; }
FNU V p_Array_mk(V t, V l) { uint64_t n = 0; for (V k = l; !(k & 1); k = FIELD(k, 1)) n++; VBuf *b = vbuffer(n); for (; !(l & 1); l = FIELD(l, 1)) b->d[b->used++] = FIELD(l, 0); return arr(b->d, n, b); }
FNU V p_Array_toList(V t, V a) { V l = N(0); for (uint64_t i = A(a)->size; i--;) l = ctor(1, 2, 0, (V[]){A(a)->d[i], l}); return l; }
#define p_Thunk_mk(t, f) ctor(0, 1, 0, (V[]){f})

/* More, for `http`. */
INL uint64_t p_UInt32_toUInt64(uint32_t a) { return a; }
INL uint8_t p_UInt8_shiftLeft(uint8_t a, uint8_t b) { return (uint8_t)(a << (b & 7)); }
INL uint64_t p_mixHash(uint64_t h, uint64_t k) { uint64_t m = 0xc6a4a7935bd1e995; uint64_t r = 47; k *= m; k ^= k >> r; k ^= m; h ^= k; h *= m; return h; }
// UTF-8 has the order of the characters.
INL uint8_t p_String_decidableLT(V a, V b) { uint64_t n = B(a)->size, m = B(b)->size; int c = memcmp(B(a)->d, B(b)->d, n < m ? n : m); return c < 0 || (!c && n < m); }
FNU V p_ByteArray_data(V a) { uint64_t n = B(a)->size; VBuf *b = vbuffer(n); for (uint64_t i = 0; i < n; i++) b->d[i] = N(B(a)->d[i]); b->used = n; return arr(b->d, n, b); }
#define OP(t, T, n, e) INL T p_##t##_##n(T a, T b) { return (T)(e); }
OP(UInt32, uint32_t, land, a & b) OP(UInt32, uint32_t, lor, a | b) OP(UInt32, uint32_t, xor, a ^ b) OP(UInt32, uint32_t, mul, a * b) OP(UInt32, uint32_t, shiftLeft, a << (b & 31)) OP(UInt32, uint32_t, shiftRight, a >> (b & 31))
OP(UInt64, uint64_t, add, a + b) OP(UInt64, uint64_t, sub, a - b) OP(UInt64, uint64_t, lor, a | b) OP(UInt64, uint64_t, land, a & b) OP(UInt64, uint64_t, xor, a ^ b) OP(UInt64, uint64_t, mul, a * b) OP(UInt64, uint64_t, shiftLeft, a << (b & 63))
OP(UInt8, uint8_t, add, a + b) OP(UInt8, uint8_t, sub, a - b) OP(UInt8, uint8_t, mod, b ? a % b : a) OP(UInt8, uint8_t, shiftRight, a >> (b & 7))
OP(USize, size_t, add, a + b) OP(USize, size_t, sub, a - b)
INL uint8_t p_UInt8_decLt(uint8_t a, uint8_t b) { return a < b; }
INL uint8_t p_USize_decEq(size_t a, size_t b) { return a == b; }
INL uint8_t p_USize_decLt(size_t a, size_t b) { return a < b; }
INL uint32_t p_UInt32_ofNat(V a) { return (uint32_t)LOW(a); }
INL uint64_t p_UInt64_ofNat(V a) { return LOW(a); }
INL uint8_t p_UInt8_ofNat(V a) { return (uint8_t)LOW(a); }
INL V p_UInt16_toNat(uint16_t a) { return N(a); }
INL V p_UInt64_toNat(uint64_t a) { return big(a); }
INL uint8_t p_UInt8_xor(uint8_t a, uint8_t b) { return a ^ b; }
INL uint8_t p_UInt8_lor(uint8_t a, uint8_t b) { return a | b; }
INL uint32_t p_UInt32_complement(uint32_t a) { return ~a; }
INL uint32_t p_UInt32_mod(uint32_t a, uint32_t b) { return b ? a % b : a; }
INL uint8_t p_String_compare(V a, V b) { uint64_t n = B(a)->size, m = B(b)->size; int c = memcmp(B(a)->d, B(b)->d, n < m ? n : m); return c < 0 || (!c && n < m) ? 0 : !c && n == m ? 1 : 2; }
INL uint8_t p_String_Pos_Raw_isValid(V s, V i) { uint64_t at = SAT(i); return at == B(s)->size || (at < B(s)->size && (B(s)->d[at] & 0xC0) != 0x80); }
#define p_String_Internal_extract p_String_Pos_Raw_extract
#define p_String_Internal_length p_String_length
#define p_String_Internal_next p_String_Pos_Raw_next
// How many letters begin before this place, where a letter is, or the end if there is none, and the same letter some times more.
FNU V p_String_Internal_offsetOfPos(V s, V p) { uint64_t to = SAT(p), n = 0; int k; for (uint64_t i = 0; i < to && i < B(s)->size; i += k) { charAt(B(s)->d + i, &k); n++; } return N(n); }
FNU V p_String_Internal_posOf(V s, uint32_t c) { int k; for (uint64_t i = 0; i < B(s)->size; i += k) if (charAt(B(s)->d + i, &k) == c) return N(i); return N(B(s)->size); }
FNU V p_String_Internal_pushn(V s, uint32_t c, V n) { uint8_t d[4]; int k = putChar(d, c); uint64_t m = SAT(n), z = B(s)->size; if (m > (1ull << 40)) stop("no memory"); if (!m) return s; Buf *b = buffer(z + m * k); memcpy(b->d, B(s)->d, z); for (uint64_t i = 0; i < m; i++) memcpy(b->d + z + i * k, d, k); b->used = z + m * k; return view(b->d, b->used, b); }
// It copies all, each time.
FNU V p_ByteArray_set_b(V a, V i, uint8_t x) { uint64_t n = B(a)->size, at = SAT(i); if (at >= n) return a; Buf *b = buffer(n); memcpy(b->d, B(a)->d, n); b->d[at] = x; b->used = n; return view(b->d, n, b); }
INL uint16_t p_UInt16_ofNat(V a) { return (uint16_t)LOW(a); }
INL uint16_t p_UInt32_toUInt16(uint32_t a) { return (uint16_t)a; }
INL uint8_t p_UInt32_toUInt8(uint32_t a) { return (uint8_t)a; }
INL uint8_t p_UInt64_toUInt8(uint64_t a) { return (uint8_t)a; }
INL uint32_t p_UInt8_toUInt32(uint8_t a) { return a; }
INL V p_getObjTagNat(V t, V x) { return N(tagV(x)); }
INL uint8_t p_ByteArray_uget(V a, size_t i, V h) { return B(a)->d[i]; }
INL V p_ByteArray_push(V a, uint8_t c) { return behind(B(a), &c, 1); }
FNU V p_ByteArray_mk(V l) { uint64_t n = A(l)->size; Buf *b = buffer(n); for (uint64_t i = 0; i < n; i++) b->d[i] = (uint8_t)U(A(l)->d[i]); b->used = n; return view(b->d, n, b); }
#define p_Array_emptyWithCapacity p_Array_mkEmpty
INL V p_Array_get_bInternal(V t, V none, V a, V i) { if (U(i) < A(a)->size) return A(a)->d[U(i)]; fprintf(stderr, "a place outside of an array\n"); return none; }
FNU V p_Array_replicate(V t, V n, V x) { VBuf *b = vbuffer(U(n)); for (uint64_t i = 0; i < U(n); i++) b->d[i] = x; b->used = U(n); return arr(b->d, U(n), b); }
// Nobody knows here whether others see this array too, so it is copied. With ownership in the types it would be changed in its place.
static uint64_t copies;
// For a function that wants it as its own, if somebody else may still have it.
static uint64_t unasked; static OWN int asked;
FNU V copied(V x) { if (x & 1 || ((Obj *)x)->tag != LIST) return x; if (!asked && inCells(A(x)->d)) COUNTED(unasked, 1); uint64_t n = A(x)->size; VBuf *b = vbuffer(n); memcpy(b->d, A(x)->d, 8 * n); b->used = n; COUNTED(copies, n); return arr(b->d, n, b); }
FNU int hasArray(V x) {
  for (;;) {
    if (x & 1) return 0; Obj *o = (Obj *)x; if (o->tag == LIST) return 1; if (o->tag > 0xF0 || !o->n) return o->tag == 0xF5;
    for (uint32_t i = 0; i + 1 < o->n; i++) if (hasArray(o->f[i])) return 1;
    x = o->f[o->n - 1];
  }
}
FNU V newDeep(V x) {
  if (x & 1) return x;
  Obj *o = (Obj *)x; if (o->tag == LIST) { x = copied(x); V *d = A(x)->d; for (uint64_t i = 0, n = A(x)->size; i < n; i++) if (!(d[i] & 1)) d[i] = newDeep(d[i]); return x; }
  if (o->tag > 0xF0) { if (o->tag == 0xF5) stop("an array was used after it was handed over"); return x; }
  V first = x, *to = &first;
  // By its last field, so that a long list needs no deep stack.
  for (;;) {
    Obj *n = 0; size_t s = 8 + 8 * o->n + o->extra;
    for (uint32_t i = 0; i + 1 < o->n; i++) { V y = newDeep(o->f[i]); if (y != o->f[i]) { if (!n) { n = get(s); memcpy(n, o, s); } n->f[i] = y; } }
    if (!n) { n = get(s); memcpy(n, o, s); } *to = (V)n; if (!o->n) return first;
    to = &n->f[o->n - 1]; x = *to; if (x & 1) return first; o = (Obj *)x;
    if (o->tag > 0xF0) { *to = newDeep(x); return first; }
  }
}
// All arrays in there get a place of their own. What has none in it stays as it is.
FNU V copiedDeep(V x) { return hasArray(x) ? newDeep(x) : x; }
FNU Obj *again1(V x) { Obj *o = (Obj *)x; size_t s = 8 + 8 * o->n + o->extra; Obj *p = get(s); memcpy(p, o, s); return p; }
FNU V p_Array_set(V t, V a, V i, V x, V h) { uint64_t n = A(a)->size; VBuf *b = vbuffer(n); memcpy(b->d, A(a)->d, 8 * n); b->d[U(i)] = x; b->used = n; COUNTED(copies, n); return arr(b->d, n, b); }
INL V p_Array_set_b(V t, V a, V i, V x) { if (U(i) < A(a)->size) return p_Array_set(t, a, i, x, E); fprintf(stderr, "a place outside of an array\n"); return copied(a); }   // Who changes what comes out relies on its being a new one.
INL V p_Array_uset(V t, V a, size_t i, V x, V h) { return p_Array_set(t, a, N(i), x, h); }
INL V p_Array_uget(V t, V a, size_t i, V h) { return A(a)->d[i]; }
INL size_t p_Array_usize(V t, V a) { return A(a)->size; }
FNU V p_Array_swap(V t, V a, V i, V j, V h, V k) { V x = A(a)->d[U(i)], y = A(a)->d[U(j)]; return p_Array_set(t, p_Array_set(t, a, i, y, h), j, x, k); }
// It remembers what came out only where that lives as long as it does itself.
FNU V p_Thunk_get(V t, V x) { Obj *o = (Obj *)x; if (o->tag == 1) return o->f[0]; V r = app(o->f[0], 1, (V[]){E}); if (here.now && (uint8_t *)x >= here.now->d && (uint8_t *)x < here.end) { o->f[0] = r; o->tag = 1; } return r; }

/* Changes in the place, where nobody else has the array. */
#ifdef CHECK
static uint64_t deaths;
// The same places under a new head. Whoever still has the old head is stopped.
FNU V handed(V old) { Arr *a = A(old); if (!staying && forever0 && (size_t)((uint8_t *)a->d - forever0) < ((size_t)1 << 32) && a->size) { fprintf(stderr, "own: a value that stays was changed in its place\n"); abort(); } V x = arr(a->d, a->size, a->b); a->tag = DEAD; COUNTED(deaths, 1); return x; }
#else
#define handed(a) (a)
#endif
INL V p_Array_set_own(V t, V a, V i, V x, V h) { a = handed(a); V *s = &A(a)->d[U(i)]; *s = x; wrote(s); return a; }
INL V p_Array_set_b_own(V t, V a, V i, V x) { a = handed(a); if (U(i) < A(a)->size) { V *s = &A(a)->d[U(i)]; *s = x; wrote(s); } else fprintf(stderr, "a place outside of an array\n"); return a; }
INL V p_Array_uset_own(V t, V a, size_t i, V x, V h) { a = handed(a); V *s = &A(a)->d[i]; *s = x; wrote(s); return a; }
INL V p_Array_swap_own(V t, V a, V i, V j, V h, V k) { a = handed(a); V *d = A(a)->d, x = d[U(i)]; d[U(i)] = d[U(j)]; d[U(j)] = x; wrote(&d[U(i)]); wrote(&d[U(j)]); return a; }

/* For tables. The hash is the one of Lean, so that the order in a table is the same. */
INL uint64_t p_String_hash(V s) {
  const uint64_t m = 0xc6a4a7935bd1e995ull; uint64_t n = B(s)->size, h = 11 ^ (n * m); const uint8_t *d = B(s)->d, *e = d + (n & ~7ull);
  for (; d != e; d += 8) { uint64_t k; memcpy(&k, d, 8); k *= m; k ^= k >> 47; k *= m; h ^= k; h *= m; }
  if (n & 7) { uint64_t k = 0; memcpy(&k, d, n & 7); h ^= k; h *= m; }
  h ^= h >> 47; h *= m; h ^= h >> 47; return h;
}
INL size_t p_UInt64_toUSize(uint64_t a) { return a; }
OP(USize, size_t, land, a & b) OP(USize, size_t, shiftRight, a >> (b & 63))
INL V p_USize_toNat(size_t a) { return big(a); }
#define p_Array_propagateMark(t, u, a, b) (b)
// A copy on purpose: all arrays in there, as far as one comes without going through an array.
FNU V copyOf(V x) {
  V first = 0, *to = &first;
  for (;;) {
    if (x & 1 || ((Obj *)x)->tag > 0xF0) { *to = copied(x); return first; }
    Obj *n = again1(x); *to = (V)n; if (!n->n) return first;
    for (uint32_t i = 0; i + 1 < n->n; i++) n->f[i] = copyOf(n->f[i]);
    to = &n->f[n->n - 1]; x = *to;
  }
}
FNU V copyMeant(V x) { asked++; x = copyOf(x); asked--; return x; }
#define p_Tsunagi_copy(t, x) copyMeant(x)
#define p_Tsunagi_copy__redArg(x) copyMeant(x)
#include "byhand.h"
#include "small.h"
#include "tidy.h"
#include "calls.h"
