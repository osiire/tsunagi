// A loop that goes on for long. Nothing is given back while a task has its turn, so a loop that makes something large in each round would need all of it at once.
// A loop is a function that calls itself at its end. There only its inputs are alive, of all that it has made. So these are moved together, and the rest is free.
// What was there when the loop began stays where it is, and so does the rest of the piece in which it began (`m`).
// What is older can only point to what is newer where an array was changed in its place. Such an array is always found by way of its new head, or by way of other arrays,
// and what was written into a cell is in `slots`. And some functions make what holds something before what it holds, so that the one may lie at the end of `m` and the other behind it:
// so what lies in `m` is looked at too. Whoever is older than that and no array needs no look.
#ifndef TIDY
#define TIDY ((size_t)16 << 20)
#define TIMES 2
#endif
// For tests: with CHUNK 4096, TIDY 0 and TIMES 0 it is done in almost every round.
enum { MOVED = 0xF6 };
#define GONE (~(uint64_t)0)
typedef struct { uint64_t lo, hi; } Span;
typedef struct { VBuf *b; uint64_t done; } Seen;
static OWN struct { Chunk *m; Span *young; size_t n, last; V **todo; size_t k, most; Seen *seen; size_t used, cap; } T;
FNU void *grown(void *p, size_t n) { p = realloc(p, n); if (!p) stop("no memory"); return p; }
static int bySpan(const void *a, const void *b) { uint64_t x = ((const Span *)a)->lo, y = ((const Span *)b)->lo; return x < y ? -1 : x > y; }
INL int young(const void *p) {
  uint64_t x = (uint64_t)p; Span *s = T.young; if (x >= s[T.last].lo && x < s[T.last].hi) return 1;
  size_t a = 0, b = T.n; while (a < b) { size_t c = (a + b) / 2; if (s[c].hi <= x) a = c + 1; else b = c; }
  if (a < T.n && x >= s[a].lo) { T.last = a; return 1; } return 0;
}
INL void toSee(V *s) { if (*s & 1) return; if (T.k == T.most) { T.most = T.most ? 2 * T.most : 1024; T.todo = grown(T.todo, T.most * sizeof *T.todo); } T.todo[T.k++] = s; }
// How many places of this older array were looked at.
FNU uint64_t *doneOf(VBuf *b) {
  if (2 * T.used >= T.cap) { Seen *o = T.seen; size_t n = T.cap; T.cap = n ? 2 * n : 256; T.seen = calloc(T.cap, sizeof *T.seen); if (!T.seen) stop("no memory"); T.used = 0;
    for (size_t i = 0; i < n; i++) if (o[i].b) *doneOf(o[i].b) = o[i].done; free(o); }
  size_t i = ((uint64_t)b >> 4) * 0x9E3779B97F4A7C15ull >> 20 & (T.cap - 1); while (T.seen[i].b && T.seen[i].b != b) i = (i + 1) & (T.cap - 1);
  if (!T.seen[i].b) { T.seen[i].b = b; T.used++; } return &T.seen[i].done;
}
FNU void places(Arr *a) {
  VBuf *b = a->b; if (!b || inCells(b)) return; uint64_t end = (uint64_t)(a->d - b->d) + a->size;
  if (!young(b)) { uint64_t *k = doneOf(b), from = *k; if (from < end) { *k = end; for (uint64_t i = from; i < end; i++) toSee(&b->d[i]); } return; }
  // In the old place of one that has moved: where it is now. How much of it was looked at stands in `used` of the new one: what nobody sees is not brought along.
  VBuf *c; if (b->cap == GONE) c = (VBuf *)b->used; else { c = vbuffer(b->cap); c->used = 0; b->cap = GONE; b->used = (uint64_t)c; }
  for (uint64_t i = c->used; i < end; i++) { c->d[i] = b->d[i]; toSee(&c->d[i]); }
  if (c->used < end) c->used = end;
  a->d = c->d + (a->d - b->d); a->b = c;
}
FNU void bytesMove(Bytes *o) {
  Buf *b = o->b;
  if (!b) { if (o->size && young(o->d)) { uint64_t n = (o->size + 7) & ~7ull; Buf *c = buffer(n); memcpy(c->d, o->d, o->size); c->used = n; o->d = c->d; } return; }
  if (!young(b)) return;
  Buf *c; if (b->cap == GONE) c = (Buf *)b->used; else { c = buffer(b->cap); c->used = b->used; memcpy(c->d, b->d, b->used); b->cap = GONE; b->used = (uint64_t)c; }
  o->d = c->d + (o->d - b->d); o->b = c;
}
FNU void moveAll(void) {
  while (T.k) {
    V *s = T.todo[--T.k], x = *s; if (x & 1) continue; Obj *o = (Obj *)x;
    if (!young(o)) {
      if (o->tag == LIST) places((Arr *)o);
      else if ((size_t)((uint8_t *)o - T.m->d) < T.m->size && (o->tag < 0xF0 || o->tag == FUN)) {
        uint64_t *k = doneOf((VBuf *)o); if (*k) continue; *k = 1;
        if (o->tag == FUN) { Clo *c = (Clo *)o; for (uint32_t i = 0; i < c->have; i++) toSee(&c->a[i]); } else for (uint32_t i = 0; i < o->n; i++) toSee(&o->f[i]);
      }
      continue;
    }
    if (o->tag == MOVED) { *s = o->f[0]; continue; }
    size_t n = o->tag == TEXT ? sizeof(Bytes) : o->tag == LIST || o->tag == 0xF5 ? sizeof(Arr) : o->tag == FUN ? sizeof(Clo) + 8 * ((Clo *)o)->have : 8 + 8 * (size_t)o->n + o->extra;
    Obj *p = get(n); memcpy(p, o, n); o->tag = MOVED; o->f[0] = (V)p; *s = (V)p;
    if (p->tag == TEXT) bytesMove((Bytes *)p);
    else if (p->tag == LIST) places((Arr *)p);
    else if (p->tag == FUN) { Clo *c = (Clo *)p; for (uint32_t i = 0; i < c->have; i++) toSee(&c->a[i]); }
    else if (p->tag < 0xF0) for (uint32_t i = 0; i < p->n; i++) toSee(&p->f[i]);
  }
}
static uint64_t tidied;
#define NEWER(m) (here.now->before + here.now->size - (m)->before - (m)->size)
// It waits until there is twice as much as was alive the last time, so all the moving together is no more than what the loop itself does.
FNU __attribute__((noinline)) int full(Chunk *m) { return m && !staying && NEWER(m) > TIDY + TIMES * m->live; }
FNU __attribute__((noinline, cold)) void compact(Chunk *m, V *x, int n) {
  size_t k = 0; Chunk *from = m->next, *rest = here.now->next; here.now->next = 0;
  for (Chunk *c = from; c; c = c->next) k++;
  T.young = grown(0, k * sizeof *T.young); T.n = k; T.last = 0; k = 0;
  for (Chunk *c = from; c; c = c->next) T.young[k++] = (Span){ (uint64_t)c->d, (uint64_t)c->d + c->size };
  T.m = m; qsort(T.young, k, sizeof *T.young, bySpan);
  m->next = rest; here.now = m; here.at = here.end = m->d + m->size;
  for (int i = 0; i < n; i++) toSee(&x[i]);
  for (size_t i = 0; i < nslots; i++) toSee(slots[i]);
  moveAll(); m->live = NEWER(m) + 8 * nslots; COUNTED(tidied, 1);
  for (Chunk *c = from; c;) { Chunk *q = c->next; here.all -= c->size; giveBack(c); c = q; }
  free(T.young); free(T.seen); T.young = 0; T.seen = 0; T.used = T.cap = 0;
  if (T.most > 1 << 16) { free(T.todo); T.todo = 0; T.most = 0; }
}
