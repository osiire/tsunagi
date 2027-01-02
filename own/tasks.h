// Tasks and the event loop. A task is one struct of a size that is known when the program is made: no stack, no closures. Included after the generated `Task`.
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <netinet/tcp.h>
#include <sys/epoll.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>
enum { READY, LATE, NEWS, GO };
#define NEVER UINT64_MAX

/* What a task keeps while it waits. Each value has a block of its own, so the task owns it, and nothing is counted. */
struct Block { Block *next; V root; size_t size; uint8_t live; uint64_t d[]; };
static uint64_t blocks, kept_bytes, turns_all;
extern char __executable_start, _end;
// It was there before all requests, and stays.
INL int always(V x) { uint8_t *p = (uint8_t *)x; return (size_t)(p - forever0) < ((size_t)1 << 32) || (p >= (uint8_t *)&__executable_start && p < (uint8_t *)&_end); }
// A lock. 0: free, 1: taken, 2: taken, and somebody sleeps.
#if THREADS > 1
#include <linux/futex.h>
#include <sys/syscall.h>
#define futex(p, op, v) syscall(SYS_futex, p, op | FUTEX_PRIVATE_FLAG, v, 0, 0, 0)
#ifdef SHAKE
static void shake(void);
#else
#define shake()
#endif
FNU __attribute__((noinline)) void lockSlow(int *l) {
  for (int i = 0; i < 100; i++) { __builtin_ia32_pause(); int z = 0; if (!__atomic_load_n(l, __ATOMIC_RELAXED) && __atomic_compare_exchange_n(l, &z, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return; }
  while (__atomic_exchange_n(l, 2, __ATOMIC_ACQUIRE)) futex(l, FUTEX_WAIT, 2);
}
INL void lockAt(int *l) { shake(); int z = 0; if (!__atomic_compare_exchange_n(l, &z, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) lockSlow(l); }
INL void unlockAt(int *l) { if (__atomic_exchange_n(l, 0, __ATOMIC_RELEASE) == 2) futex(l, FUTEX_WAKE, 1); }
#define QUIT(n) do { fflush(stderr); _exit(n); } while (0)
#else
#define lockAt(l) ((void)0)
#define unlockAt(l) ((void)0)
#define QUIT(n) exit(n)
#endif
#define UP(n) (((n) + 7) & ~(size_t)7)
FNU size_t measure(V x) {
  size_t all = 0;
  for (;;) {
    if (x & 1 || always(x)) return all;
    switch (((Obj *)x)->tag) {
      case TEXT: return all + sizeof(Bytes) + UP(B(x)->size);
      case LIST: { Arr *a = A(x); all += sizeof(Arr) + 8 * a->size; for (uint64_t i = 0; i < a->size; i++) all += measure(a->d[i]); return all; }
      case FUN: { Clo *c = (Clo *)x; all += sizeof *c + 8 * c->have; for (uint32_t i = 0; i < c->have; i++) all += measure(c->a[i]); return all; }
      default: { Obj *o = (Obj *)x; all += 8 + 8 * o->n + UP(o->extra); if (!o->n) return all; for (uint32_t i = 0; i + 1 < o->n; i++) all += measure(o->f[i]); x = o->f[o->n - 1]; }
    }
  }
}
FNU V moved(V x, uint8_t **at) {
  V first = 0, *to = &first;
  for (;;) {
    if (x & 1 || always(x)) { *to = x; return first; }
    uint8_t *p = *at; *to = (V)p;
    switch (((Obj *)x)->tag) {
      case TEXT: { Bytes *b = (Bytes *)p; *b = *B(x); b->d = p + sizeof *b; b->b = 0; memcpy(b->d, B(x)->d, b->size); *at = p + sizeof *b + UP(b->size); return first; }
      case LIST: { Arr *a = (Arr *)p; *a = *A(x); a->d = (V *)(p + sizeof *a); a->b = 0; *at = p + sizeof *a + 8 * a->size; for (uint64_t i = 0; i < a->size; i++) a->d[i] = moved(A(x)->d[i], at); return first; }
      case FUN: { Clo *c = (Clo *)p, *o = (Clo *)x; *c = *o; *at = p + sizeof *c + 8 * o->have; for (uint32_t i = 0; i < o->have; i++) c->a[i] = moved(o->a[i], at); return first; }
      default: { Obj *o = (Obj *)x, *n = (Obj *)p; size_t s = 8 + 8 * o->n + UP(o->extra); memcpy(n, o, s); *at = p + s; if (!o->n) return first;
        for (uint32_t i = 0; i + 1 < o->n; i++) n->f[i] = moved(o->f[i], at); x = o->f[o->n - 1]; to = &n->f[o->n - 1]; }
    }
  }
}
FNU Block *block(V x) { size_t n = measure(x); Block *b = malloc(sizeof *b + n); if (!b) stop("no memory"); COUNTED(blocks, 1); COUNTED(kept_bytes, n); uint8_t *at = (uint8_t *)b->d; b->root = moved(x, &at); b->size = n; b->live = 1; return b; }
FNU __attribute__((noinline)) void holdIt(Task *t, V *s) {
  for (Block *b = t->own; b; b = b->next) if (b->root == *s) { b->live = 1; return; }
  Block *b = block(*s); b->next = t->own; t->own = b; *s = b->root;
}
INL void hold(Task *t, V *s) { if (!(*s & 1) && !always(*s)) holdIt(t, s); }
INL void holdH(Task *t, H *h) { hold(t, &h->rest); hold(t, &h->val); }
// After all that is needed was held: the rest goes.
INL void letGo(Task *t) { Block **p = &t->own; while (*p) { Block *b = *p; if (b->live) { b->live = 0; p = &b->next; } else { *p = b->next; free(b); } } }

/* Cells. What is in one lies in its place, or was there before all requests. A function changes it there, and only what is new has to move in.
   Nothing in there moves afterwards. What is still of use gets a mark, a little after each task, and the places without a mark are taken again.
   A value that comes into a cell, or is written somewhere in it, while marks are made gets one at once. So none can be missed. */
#define PAGE 16384
typedef struct { uint32_t size, len, next, epoch[2]; uint64_t bits[2][PAGE / 16 / 64]; } Page;  // size: of each place. 1: one thing of `len` pages begins here. 2: it goes on, and `len` says where it began
enum { NONE = 0xFFFFFFFF, CLASSES = 24 };
typedef struct { void *p; uint64_t i; } Todo;
typedef struct { uint32_t at, len; } Run;
typedef struct { uint32_t first, last, now, place; } Class;
typedef struct { V v; uint8_t *base; Page *page; uint32_t top, cycle; int marking; Class k[CLASSES]; size_t live, marked, since, step; Todo *todo; size_t ntodo, mtodo; int resting; uint64_t version, *then; Run *run; size_t nrun, mrun, run0; uint64_t movedIn; uint32_t watchers; } Cell;
static _Alignas(128) Cell C[NCELLS + 1]; static _Alignas(128) uint64_t dirty; static _Alignas(128) uint64_t cycles; static uint64_t maxPause;
FNU uint64_t movedIn(void) { uint64_t n = 0; for (int i = 0; i < NCELLS; i++) n += C[i].movedIn; return n; }
static uint16_t sizeOf[CLASSES]; static uint8_t classOf[2048 / 16 + 1];
INL int inside1(Cell *c, const void *p) { return (size_t)((const uint8_t *)p - c->base) < SPACE; }
// The first page of `n` free ones in a row.
FNU uint32_t pages(Cell *c, uint32_t n) {
  for (size_t i = c->run0; i < c->nrun; i++) { Run *r = &c->run[i]; if (r->len >= n) { uint32_t p = r->at; r->at += n; r->len -= n; while (c->run0 < c->nrun && !c->run[c->run0].len) c->run0++; return p; } }
  if (c->top + (size_t)n > SPACE / PAGE) stop("a cell is too large");
  uint32_t p = c->top; c->top += n; return p;
}
INL void setBit(Cell *c, Page *g, uint32_t i, uint32_t cycle) { int w = cycle & 1; if (g->epoch[w] != cycle) { g->epoch[w] = cycle; memset(g->bits[w], 0, sizeof g->bits[w]); } g->bits[w][i >> 6] |= 1ull << (i & 63); }
FNU void *cellGet(Cell *c, size_t n) {
  if (n > 2048) {
    uint32_t k = (n + PAGE - 1) / PAGE, p = pages(c, k); Page *g = &c->page[p]; g->size = 1; g->len = k; for (uint32_t i = 1; i < k; i++) { g[i].size = 2; g[i].len = p; }
    c->since += (size_t)k * PAGE; if (c->marking) { setBit(c, g, 0, c->cycle + 1); c->marked += (size_t)k * PAGE; } return c->base + (size_t)p * PAGE;
  }
  int q = classOf[(n + 15) / 16]; Class *k = &c->k[q]; uint32_t size = sizeOf[q], most = PAGE / size;
  for (;;) {
    if (k->now == NONE) {
      uint32_t p = pages(c, 1); Page *g = &c->page[p]; g->size = size; g->next = NONE; g->epoch[0] = g->epoch[1] = 0;
      if (k->last == NONE) k->first = p; else c->page[k->last].next = p;
      k->last = k->now = p; k->place = 0;
    }
    Page *g = &c->page[k->now]; uint32_t i = k->place; int w = c->cycle & 1;
    if (g->epoch[w] == c->cycle) while (i < most) { uint64_t f = ~g->bits[w][i >> 6] >> (i & 63); if (f) { i += __builtin_ctzll(f); break; } i = (i | 63) + 1; }
    if (i >= most) { k->now = g->next; k->place = 0; continue; }
    k->place = i + 1; c->since += size; if (c->marking) { setBit(c, g, i, c->cycle + 1); c->marked += size; }
    return c->base + (size_t)k->now * PAGE + (size_t)i * size;
  }
}
// Gives the thing a mark. Whether it had none yet.
FNU int mark(Cell *c, const void *p) {
  size_t o = (const uint8_t *)p - c->base; Page *g = &c->page[o / PAGE]; uint32_t i = 0; size_t s;
  if (g->size >= 16) { i = o % PAGE / g->size; s = g->size; } else { if (g->size == 2) g = &c->page[g->len]; if (g->size != 1) stop("a cell points to nothing"); s = (size_t)g->len * PAGE; }
  uint32_t n = c->cycle + 1; if (g->epoch[n & 1] == n && g->bits[n & 1][i >> 6] >> (i & 63) & 1) return 0;
  setBit(c, g, i, n); c->marked += s; return 1;
}
FNU void later1(Cell *c, void *p, uint64_t i) { if (c->ntodo == c->mtodo) { c->mtodo = c->mtodo ? 2 * c->mtodo : 1024; c->todo = realloc(c->todo, c->mtodo * sizeof *c->todo); if (!c->todo) stop("no memory"); } c->todo[c->ntodo++] = (Todo){ p, i }; c->resting = 0; }
enum { THING = -1 };
INL void shade(Cell *c, V x) { if (!(x & 1) && inside1(c, (void *)x) && mark(c, (void *)x)) later1(c, (void *)x, THING); }
INL void shadeText(Cell *c, Bytes *t) { if (t->b && inside1(c, t->b)) mark(c, t->b); else if (t->size && inside1(c, t->d)) mark(c, t->d); }
// All places up to `used` count, also those behind the end of the array that one sees. What is written there later is marked when it is written.
INL void shadePlaces(Cell *c, VBuf *b) { if (b && inside1(c, b) && mark(c, b)) later1(c, b, 0); }
FNU void markSome(Cell *c, size_t n) {
  while (n && c->ntodo) {
    Todo t = c->todo[--c->ntodo]; n--;
    if (t.i != (uint64_t)THING) { VBuf *b = t.p; uint64_t e = b->used - t.i > 256 ? t.i + 256 : b->used; if (e < b->used) later1(c, b, e); for (uint64_t i = t.i; i < e; i++) shade(c, b->d[i]); n -= n < 16 ? n : 16; continue; }
    Obj *o = t.p;
    switch (o->tag) {
      case TEXT: shadeText(c, (Bytes *)o); break;
      case LIST: shadePlaces(c, ((Arr *)o)->b); break;
      case FUN: for (uint32_t i = 0; i < ((Clo *)o)->have; i++) shade(c, ((Clo *)o)->a[i]); break;
      case WORD: case 0xF5: break;
      default: for (uint32_t i = 0; i < o->n; i++) shade(c, o->f[i]);
    }
  }
}
#ifdef CHECK
// Everything without a mark is made unreadable, so that whoever still looks there is found out.
FNU void spoil(Cell *c) {
  uint32_t n = c->cycle; for (uint32_t p = 0; p < c->top; p++) { Page *g = &c->page[p]; uint8_t *d = c->base + (size_t)p * PAGE; int on = g->epoch[n & 1] == n;
    if (g->size == 1) { if (!on) memset(d, 0xAB, (size_t)g->len * PAGE); } else if (g->size >= 16) for (uint32_t i = 0; i < PAGE / g->size; i++) if (!on || !(g->bits[n & 1][i >> 6] >> (i & 63) & 1)) memset(d + i * g->size, 0xAB, g->size); }
}
#endif
FNU void freeRun(Cell *c, uint32_t p, uint32_t n) {
  if (c->nrun && c->run[c->nrun - 1].at + c->run[c->nrun - 1].len == p) { c->run[c->nrun - 1].len += n; return; }
  if (c->nrun == c->mrun) { c->mrun = c->mrun ? 2 * c->mrun : 64; c->run = realloc(c->run, c->mrun * sizeof *c->run); if (!c->run) stop("no memory"); } c->run[c->nrun++] = (Run){ p, n };
}
// All marks are made: pages without one are free, and the others are gone through again from the first.
FNU void cycleDone(Cell *c) {
  uint32_t n = ++c->cycle; c->marking = 0; c->resting = 0; c->live = c->marked; c->since = 0; COUNTED(cycles, 1);
#ifdef CHECK
  spoil(c);
#endif
  c->nrun = c->run0 = 0; for (int i = 0; i < CLASSES; i++) c->k[i] = (Class){ NONE, NONE, NONE, 0 };
  for (uint32_t p = 0; p < c->top;) {
    Page *g = &c->page[p]; uint32_t k = g->size == 1 ? g->len : 1;
    if (g->size == 0 || g->epoch[n & 1] != n) { for (uint32_t i = 0; i < k; i++) { g[i].size = 0; g[i].epoch[0] = g[i].epoch[1] = 0; } freeRun(c, p, k); }
    else if (g->size >= 16) { Class *q = &c->k[classOf[g->size / 16]]; g->next = NONE; if (q->last == NONE) q->first = q->now = p; else c->page[q->last].next = p; q->last = p; }
    p += k;
  }
}
// The bytes and the places of an array keep the room behind them, so that adding one at a time stays cheap.
INL uint64_t room(uint64_t size, uint64_t cap, int tail) { return tail && cap > size ? (cap < 2 * size + 16 ? cap : 2 * size + 16) : size; }
FNU void textIn(Cell *c, Bytes *n, const Bytes *o) {
  if (!o->size) { n->d = (uint8_t *)""; n->b = 0; return; }
  uint64_t k = room(o->size, o->b ? o->b->cap : 0, o->b && o->d == o->b->d && o->b->used == o->size);
  Buf *b = cellGet(c, sizeof *b + k); b->cap = k; b->used = o->size; memcpy(b->d, o->d, o->size); n->d = b->d; n->b = b;
}
INL int alwaysAt(const void *p) { return always((V)p); }
// Brings in what is not there yet.
FNU V bring(Cell *c, V x) {
  V first = 0, *to = &first;
  for (;;) {
    if (x & 1 || always(x)) { *to = x; return first; }
    if (inside1(c, (void *)x)) { if (c->marking) shade(c, x); *to = x; return first; }
    Obj *o = (Obj *)x;
    switch (o->tag) {
      case TEXT: { Bytes *n = cellGet(c, sizeof *n); *n = *B(x); *to = (V)n; c->movedIn += sizeof *n; if (alwaysAt(n->d)) n->b = 0; else if (!inside1(c, n->d)) { textIn(c, n, B(x)); c->movedIn += n->size; } else if (c->marking) shadeText(c, n); return first; }
      case LIST: { Arr *a = (Arr *)x, *n = cellGet(c, sizeof *n); *n = *a; *to = (V)n; c->movedIn += sizeof *n; if (inside1(c, n->d)) { if (c->marking) shadePlaces(c, n->b); return first; }
        uint64_t k = room(a->size, a->b ? a->b->cap : 0, a->b && a->d == a->b->d && a->b->used == a->size);
        VBuf *b = cellGet(c, sizeof *b + 8 * k); b->cap = k; b->used = a->size; n->d = b->d; n->b = b; c->movedIn += 8 * a->size;
        for (uint64_t i = 0; i < a->size; i++) b->d[i] = bring(c, a->d[i]); return first; }
      case FUN: { Clo *f = (Clo *)x, *n = cellGet(c, sizeof *n + 8 * f->have); *n = *f; *to = (V)n; c->movedIn += sizeof *n; for (uint32_t i = 0; i < f->have; i++) n->a[i] = bring(c, f->a[i]); return first; }
      case 0xF5: stop("an array was used after it was handed over");
      default: { size_t s = 8 + 8 * o->n + UP(o->extra); Obj *n = cellGet(c, s); memcpy(n, o, s); *to = (V)n; c->movedIn += s; if (!n->n) return first;
        for (uint32_t i = 0; i + 1 < n->n; i++) n->f[i] = bring(c, n->f[i]); x = n->f[n->n - 1]; to = &n->f[n->n - 1]; continue; }
    }
  }
}
#ifndef SLACK
#define SLACK (c->live > 1 << 18 ? c->live : 1 << 18)  // how much comes in before marks are made again
#define MARKS (500 + c->step / 32)                     // how many are made after a task: always enough to be done before as much again has come in
#endif
#if THREADS > 1
#define SOON(i) do { Cell *q_ = &C[i]; Cell *c = q_; if (c->marking || c->since > SLACK) __atomic_fetch_or(&dirty, 1ull << ((i) & 63), __ATOMIC_RELAXED); } while (0)
#else
#define SOON(i) (dirty |= 1ull << ((i) & 63))
#endif
INL uint64_t setCell(int i, V v) { Cell *c = &C[i]; if (c->v == v && !(touched >> (i & 63) & 1)) return 0; c->v = bring(c, v); c->version++; SOON(i); return 1ull << (i & 63); }
// After each function: what was written into arrays of cells moves in too.
INL void settle(void) {
#if THREADS > 1
  if (!locked) return;
#endif
  if (nslots) { for (size_t i = 0; i < nslots; i++) { Cell *c = &C[WHOSE(slots[i])]; *slots[i] = bring(c, *slots[i]); SOON(WHOSE(slots[i])); } nslots = 0; } touched = 0; }
// A function has given out something of a cell in which arrays change in their place. If there is such an array in it, who got it gets a copy.
FNU V apart(V x) {
  if (x & 1 || always(x)) return x;
  Obj *o = (Obj *)x; uint32_t k; size_t s; V *f;
  switch (o->tag) {
    case TEXT: case WORD: return x;
    case LIST: {
      if (inCells(A(x)->d)) { asked++; x = copied(x); asked--; }
      // It is new, or one of the region that may be in more than one place: what is in it gets the same.
      V *d = A(x)->d; for (uint64_t i = 0, n = A(x)->size; i < n; i++) { V y = apart(d[i]); if (y != d[i]) d[i] = y; } return x;
    }
    case FUN: k = ((Clo *)x)->have; f = ((Clo *)x)->a; s = sizeof(Clo) + 8 * k; break;
    default: k = o->n; f = o->f; s = 8 + 8 * k + UP(o->extra);
  }
  Obj *n = 0;
  for (uint32_t i = 0; i < k; i++) { V y = apart(f[i]); if (y != f[i]) { if (!n) { n = get(s); memcpy(n, o, s); } *(V *)((uint8_t *)n + ((uint8_t *)&f[i] - (uint8_t *)o)) = y; } }
  return n ? (V)n : x;
}
#if THREADS == 1
// Between two tasks nobody looks into a cell.
FNU void tidy(void) {
  uint64_t more = 0;
  for (int i = 0; i < NCELLS; i++) if (dirty >> (i & 63) & 1) {
    Cell *c = &C[i]; if (!c->marking && c->since <= SLACK) continue;
    struct timespec s, e; clock_gettime(CLOCK_MONOTONIC, &s);
    if (!c->marking) { c->marking = 1; c->marked = 0; c->step = c->since; shade(c, c->v); }
    size_t n = c->since; c->step = n - c->step; markSome(c, MARKS); c->step = n;
    if (c->ntodo) more |= 1ull << (i & 63); else cycleDone(c);
    clock_gettime(CLOCK_MONOTONIC, &e); uint64_t t = (e.tv_sec - s.tv_sec) * 1000000000ull + e.tv_nsec - s.tv_nsec; if (t > maxPause) maxPause = t;
  }
  dirty = more;
}
#endif
FNU void *space(size_t n) { void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) stop("no memory"); return p; }
FNU void cellsBegin(void) {
  if (!NCELLS) return;
  if (NCELLS > 64) stop("more than 64 cells");
  int k = 0; for (int s = 16; k < CLASSES; k++) { sizeOf[k] = s; s += s < 128 ? 16 : s < 256 ? 32 : s < 512 ? 64 : s < 1024 ? 128 : 256; }
  for (int i = 0, q = 0; i <= 2048 / 16; i++) { while (sizeOf[q] < 16 * i) q++; classOf[i] = q; }
  cellsSize = SPACE * NCELLS; cells0 = space(cellsSize);
  for (int i = 0; i < NCELLS; i++) { Cell *c = &C[i]; c->base = cells0 + i * SPACE; c->page = space(SPACE / PAGE * sizeof(Page)); c->cycle = 1; for (int j = 0; j < CLASSES; j++) c->k[j] = (Class){ NONE, NONE, NONE, 0 }; }
}

/* What is open. Epoll is asked once for each, and only tells changes. So we know what is ready without asking Linux again. */
typedef struct Seat Seat;
enum { R = 1, W = 2, HUP = 4, NEW = 8 };   // and above them how often Epoll has told something
#if THREADS > 1
// A line of its own for each, as their neighbours may be of other threads.
typedef struct { _Alignas(64) Task *who; Seat *seat; uint32_t ev; uint8_t want, on, maybe; } Fd;
#else
typedef struct { Task *who; uint32_t ev; uint8_t want, on, maybe; } Fd;
#endif
static Fd *fds; static uint32_t nfds; static OWN int ep; static OWN uint64_t lastNow;
// Nothing came: it is not ready any more, unless Epoll has told something since we looked.
#if THREADS > 1
INL void dry(Fd *f, uint32_t seen, uint32_t bit) { shake(); shake(); shake(); __atomic_compare_exchange_n(&f->ev, &seen, seen & ~bit, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED); }
INL void told(Fd *f, uint32_t bits) { uint32_t o = LOOK(f->ev); while (!__atomic_compare_exchange_n(&f->ev, &o, (o | bits) + NEW, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)); }
#else
INL void dry(Fd *f, uint32_t seen, uint32_t bit) { f->ev &= ~bit; }
INL void told(Fd *f, uint32_t bits) { f->ev |= bits; }
#endif
INL uint32_t bitsOf(uint32_t e) { return (e & (EPOLLRDHUP | EPOLLHUP | EPOLLERR) ? HUP | R : 0) | (e & EPOLLIN ? R : 0) | (e & (EPOLLOUT | EPOLLHUP | EPOLLERR) ? W : 0); }
INL uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return lastNow = t.tv_sec * 1000ull + t.tv_nsec / 1000000; }
INL uint64_t clockMs(void) { struct timespec t; clock_gettime(CLOCK_REALTIME, &t); return t.tv_sec * 1000ull + t.tv_nsec / 1000000; }
INL int opened(int fd) {
  if (fd >= 0) { if ((uint32_t)fd >= nfds) stop("too many open files"); TELL(fds[fd].on, 0); TELL(fds[fd].ev, 0); TELL(fds[fd].maybe, 0);
#if THREADS == 1
    fds[fd].who = 0;
#endif
  } return fd; }
static const Bytes none_ = { TEXT, 0, 0, (uint8_t *)"", 0 };
INL int passing(int e) { return e == EAGAIN || e == EINTR; }
INL int isReady(int fd, int want) { Fd *f = &fds[fd]; return LOOK(f->on) && LOOK(f->ev) & want; }
// Nothing to get there, as we know without asking.
INL int isDry(int fd) { return LOOK(fds[fd].on) && !(LOOK(fds[fd].ev) & R); }
// `maybe`: we took as much as we asked for, and do not know whether there is more. Who waits is to be told only of what is there, so Linux is asked then.
INL int readyNow(int fd, int want) {
  Fd *f = &fds[fd]; if (!isReady(fd, want)) return 0; if (!(want & R) || !LOOK(f->maybe)) return 1;
  uint32_t seen = LOOK(f->ev); struct pollfd p = { fd, POLLIN | POLLRDHUP, 0 }; if (poll(&p, 1, 0) == 0) dry(f, seen, R); TELL(f->maybe, 0); return isReady(fd, want);
}
INL int acceptOne(int fd) { uint32_t seen = LOOK(fds[fd].ev); int c = accept4(fd, 0, 0, SOCK_NONBLOCK | SOCK_CLOEXEC); if (c >= 0) TELL(fds[fd].maybe, 1); else if (errno == EAGAIN) dry(&fds[fd], seen, R); return c; }
// 0, or the error. EPERM is a file: always ready.
#if THREADS > 1
static int watch(int fd);
#else
INL int watch(int fd) { Fd *f = &fds[fd]; if (f->on) return 0; struct epoll_event e = { .events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, .data.fd = fd }; if (epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e)) return errno; f->on = 1; return 0; }
#endif
// A piece: 0 data, 1 the end, 2 nothing yet, 3 an error.
INL int pull(int fd, V most, V *data, int *e) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (LOOK(f->on) && !(seen & R)) return 2;
  uint64_t n = SAT(most); n = n > 65536 ? 65536 : n ? n : 1; Buf *b = buffer(n); ssize_t k = recv(fd, b->d, n, 0);
  if (k < 0) { *e = errno; here.at = (uint8_t *)b; if (passing(*e)) { if (*e == EAGAIN) dry(f, seen, R); return 2; } return 3; }
  // Less than asked for: there was no more. Epoll tells if something comes.
  if ((uint64_t)k < n && !(seen & HUP)) dry(f, seen, R); else TELL(f->maybe, 1);
  here.at = b->d + UP(k); b->cap = UP(k); b->used = k; if (!k) return 1; *data = view(b->d, k, b); return 0;
}
// 0 all, 1 a part, 2 an error. What is left is in the handle.
INL int push(H *h, V data, uint64_t from, int *e) {
  Fd *f = &fds[h->fd]; uint32_t seen = LOOK(f->ev); uint64_t s = B(data)->size;
  if (LOOK(f->on) && !(seen & W) && from) { h->rest = data; h->from = from; return 1; }
  ssize_t n = send(h->fd, B(data)->d + from, s - from, MSG_NOSIGNAL);
  if (n < 0) { *e = errno; if (!passing(*e)) return 2; n = 0; if (*e == EAGAIN) dry(f, seen, W); }
  if (from + n >= s) { h->rest = E; h->from = 0; return 0; }
  h->rest = data; h->from = from + n; return 1;
}
// For operations that are made from what `perform` says: a handle as Lean has it, and single calls. They may say EAGAIN without asking Linux, if that is known.
INL V handle(const H *h) { V o = ctor(0, 3, 8, (V[]){ h->from || h->rest != E ? h->rest : (V)&none_, N(h->from), N(0) }); SCALAR(uint32_t, o, 3, 0) = h->fd; SCALAR(uint32_t, o, 3, 4) = 0; return o; }
INL H handleOf(V o) { return (H){ .fd = SCALAR(uint32_t, o, 3, 0), .rest = FIELD(o, 0), .val = E, .from = U(FIELD(o, 1)) }; }
INL V ok(V x) { return ctor(1, 1, 0, (V[]){ x }); }
INL V fails(int e) { return ctor(0, 1, 0, (V[]){ N(e) }); }
INL V p_Tsunagi_Linux_Sys_send(uint32_t fd, V data, uint64_t sent, V w) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); uint64_t s = B(data)->size; if (sent > s) sent = s;
  if (sent && LOOK(f->on) && !(seen & W)) return fails(EAGAIN);
  ssize_t n = send(fd, B(data)->d + sent, s - sent, MSG_NOSIGNAL); if (n >= 0) return ok(N(n)); int e = errno; if (e == EAGAIN) dry(f, seen, W); return fails(e);
}
INL V p_Tsunagi_Linux_Sys_recv(uint32_t fd, uint32_t most, V w) { V d = E; int e = 0; switch (pull(fd, N(most), &d, &e)) { case 0: return ok(d); case 1: return ok((V)&none_); case 2: return fails(e ? e : EAGAIN); default: return fails(e); } }
INL void shut(int fd) {
#if THREADS == 1
  fds[fd].who = 0;
#endif
  TELL(fds[fd].on, 0); close(fd); }

#include "files.h"
#include "inbox.h"
#if THREADS > 1
#include "threads.h"
#else
/* Tasks. */
static Task *all, *spare, *first, *last; static uint64_t bound = NEVER, tasks; static uint32_t watchers[64];
INL void later(Task *t, int why) { t->why = why; t->queued = 1; t->next = 0; if (last) last->next = t; else first = t; last = t; }
FNU Task *fresh(void) { Task *t = spare; if (t) spare = t->next; else { t = calloc(1, sizeof *t); if (!t) stop("no memory"); } t->own = 0; t->deadline = NEVER; t->fd = t->box = -1; t->mask = 0; t->queued = 0; t->before = 0; t->behind = all; if (all) all->before = t; all = t; tasks++; return t; }
FNU void gone(Task *t) { if (!t->behind) exit(0); /* `main` is the oldest. */ letGo(t); if (t->before) t->before->behind = t->behind; else all = t->behind; if (t->behind) t->behind->before = t->before; t->next = spare; spare = t; tasks--; }
// What the steps say: go on a little later, a task is there, a task is over, and the lock of the cells.
#define yield later
#define started(t) later(t, GO)
#define later0(t) later(t, GO)
#define over(t) gone(t)
#define LOCK(g)
#define UNLOCK(g)
#define SEEN(mask) 0
INL void park(Task *t, int pc, uint64_t deadline) { t->pc = pc; t->deadline = deadline; if (deadline < bound) bound = deadline; }
INL void parkFd(Task *t, int fd, int want) { t->fd = fd; fds[fd].who = t; fds[fd].want = want; }
static void hasLetter(Task *t) { if (!t->queued) later(t, NEWS); }
INL void parkBox(Task *t, int box) { t->box = box; boxes[box].waiter = t; }
INL void parkCells(Task *t, uint64_t mask, uint64_t seen) { t->mask = mask; for (uint64_t m = mask; m; m &= m - 1) watchers[__builtin_ctzll(m)]++; }
// Who waits for one of these cells looks again.
FNU void news(uint64_t bits) { int any = 0; for (uint64_t m = bits; m; m &= m - 1) any |= watchers[__builtin_ctzll(m)]; if (!any) return; for (Task *t = all; t; t = t->behind) if (t->mask & bits && !t->queued) later(t, NEWS); }
static uint32_t rounds;
INL int tired(void) { return ++rounds > 64 || here.now != here.first; }
static void run(Task *t, int why);
INL void resume(Task *t, int why) {
  if (t->fd >= 0) { fds[t->fd].who = 0; t->fd = -1; }
  if (t->mask) { for (uint64_t m = t->mask; m; m &= m - 1) watchers[__builtin_ctzll(m)]--; t->mask = 0; }
  if (t->box >= 0) { boxes[t->box].waiter = 0; t->box = -1; }
  t->deadline = NEVER; t->queued = 0; rounds = 0; turns_all++;
  run(t, why);
  if (dirty) tidy();
  again();
}
#ifdef COUNT
#include <signal.h>
static uint64_t loops; static void tell(int x) { (void)x; fprintf(stderr, "blocks %lu, bytes kept %lu, turns %lu, chunks %lu, copied places %lu, copied of cells unasked %lu, moved into cells %lu, gone through %lu times (at most %lu us), tasks %lu, waits of epoll %lu\n", blocks, kept_bytes, turns_all, chunks, copies, unasked, movedIn(), cycles, maxPause / 1000, tasks, loops); }
#endif
FNU void loop(void) {
#ifdef COUNT
  signal(SIGUSR1, tell);
#endif
  static struct epoll_event l[256];
  for (;;) {
    // Those who are there now, and not those who come meanwhile.
    Task *end = last; while (first) { Task *t = first; first = t->next; if (!first) last = 0; resume(t, t->why); if (t == end) break; }
    uint64_t n0 = first ? 0 : bound == NEVER ? 60000 : now(); int ms = first ? 0 : bound == NEVER ? 60000 : bound <= n0 ? 0 : bound - n0 > 60000 ? 60000 : (int)(bound - n0);
#ifdef COUNT
    loops++;
#endif
    int n = epoll_wait(ep, l, 256, ms);
    for (int i = 0; i < n; i++) {
      Fd *f = &fds[l[i].data.fd]; uint32_t e = l[i].events; if (!f->on) continue;
      told(f, bitsOf(e));
      Task *t = f->who; if (t && !t->queued && f->want & f->ev) resume(t, READY);
    }
    if (bound != NEVER && now() >= bound) {
      uint64_t at = lastNow, next = NEVER;
      for (Task *t = all; t; t = t->behind) if (!t->queued) { if (t->deadline <= at) later(t, LATE); else if (t->deadline < next) next = t->deadline; }
      bound = next;
    }
  }
}
#endif
// What the program was called with. 0 if it is not text.
static char **given; static int ngiven;
FNU int wordsGiven(V *l) { *l = N(0); for (int i = ngiven; i-- > 0;) { uint64_t n = strlen(given[i]); Buf *b = buffer(n); memcpy(b->d, given[i], n); b->used = n; V x = view(b->d, n, b); if (!p_ByteArray_validateUTF8(x)) return 0; *l = ctor(1, 2, 0, (V[]){x, *l}); } return 1; }
FNU void begin(void) {
  struct rlimit r; getrlimit(RLIMIT_NOFILE, &r); nfds = r.rlim_cur > 1 << 20 ? 1 << 20 : r.rlim_cur;
  fds = mmap(0, nfds * sizeof *fds, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); ep = epoll_create1(EPOLL_CLOEXEC); if (fds == MAP_FAILED || ep < 0) stop("epoll");
#if THREADS > 1
  seatsBegin();
#endif
  void *o = stay(); leave(o); here.at = here.end = 0; more(&here, 8); again();
}
