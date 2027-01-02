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
FNU __attribute__((noinline)) void lockSlow(int *l) {
  for (int i = 0; i < 100; i++) { __builtin_ia32_pause(); int z = 0; if (!__atomic_load_n(l, __ATOMIC_RELAXED) && __atomic_compare_exchange_n(l, &z, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return; }
  while (__atomic_exchange_n(l, 2, __ATOMIC_ACQUIRE)) futex(l, FUTEX_WAIT, 2);
}
INL void lockAt(int *l) { shake(); int z = 0; if (!__atomic_compare_exchange_n(l, &z, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) lockSlow(l); }
INL void unlockAt(int *l) { if (__atomic_exchange_n(l, 0, __ATOMIC_RELEASE) == 2) futex(l, FUTEX_WAKE, 1); }
// Not `exit`, as the other threads still run. So the terminal is put right here, and after that nobody can change it any more.
#define QUIT(n) do { pthread_mutex_lock(&process); put_right(); fflush(stderr); _exit(n); } while (0)
#else
#define lockAt(l) ((void)0)
#define unlockAt(l) ((void)0)
#define QUIT(n) exit(n)
#endif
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

// 0, or the error. EPERM is a file: always ready.
#if THREADS > 1
static int watch(int fd);
#else
INL int watch(int fd) { Fd *f = &fds[fd]; if (f->on) return 0; struct epoll_event e = { .events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, .data.fd = fd }; if (epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e)) return errno; f->on = 1; return 0; }
#endif
// A handle as Lean has it.
static const Bytes none_ = { TEXT, 0, 0, (uint8_t *)"", 0 };
// The session is known by the number: it stays with the connection wherever that goes.
INL V handle(const H *h) { void *s = fds[h->fd].session; V o = ctor(0, 3, 8, (V[]){ h->from || h->rest != E ? h->rest : (V)&none_, N(h->from), s ? ctor(1, 1, 0, (V[]){ box64((uint64_t)s) }) : N(0) }); SCALAR(uint32_t, o, 3, 0) = h->fd; SCALAR(uint32_t, o, 3, 4) = 0; return o; }
INL H handleOf(V o) { uint32_t fd = SCALAR(uint32_t, o, 3, 0); V s = FIELD(o, 2); sessionOf(fd, s & 1 ? 0 : (void *)unbox64(FIELD(s, 0))); return (H){ .fd = fd, .rest = FIELD(o, 0), .val = E, .from = U(FIELD(o, 1)) }; }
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
    int rests = lyingAll && ms > 100, n = epoll_wait(ep, l, 256, rests ? 100 : ms);
    if (rests && !n) clearOut();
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
FNU void begin(void) {
  struct rlimit r; getrlimit(RLIMIT_NOFILE, &r); nfds = r.rlim_cur > 1 << 20 ? 1 << 20 : r.rlim_cur;
  fds = mmap(0, nfds * sizeof *fds, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); ep = epoll_create1(EPOLL_CLOEXEC); if (fds == MAP_FAILED || ep < 0) stop("epoll");
#if THREADS > 1
  seatsBegin();
#endif
  void *o = stay(); leave(o); here.at = here.end = 0; more(&here, 8); again();
}
// The first thread gets a stack as large as that of the others, so that it does not matter where something runs that calls itself often. Only what is used of it takes memory. The sanitizers do not know of such a stack.
#include <ucontext.h>
FNU void onStack(void (*f)(void)) {
#if !defined __SANITIZE_ADDRESS__ && !defined __SANITIZE_THREAD__
  size_t n = (size_t)1 << 30; static ucontext_t c; uint8_t *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0); if (p == MAP_FAILED) stop("no memory for a stack");
  mprotect(p, 4096, PROT_NONE); getcontext(&c); c.uc_stack.ss_sp = p; c.uc_stack.ss_size = n; c.uc_link = 0; makecontext(&c, f, 0); setcontext(&c);
#endif
  f();
}
