// Tasks and the event loop. A task is one struct of a size that is known when the program is made: no stack, no closures. Included after the generated `Task`.
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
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
FNU Block *block(V x) { size_t n = measure(x); Block *b = malloc(sizeof *b + n); if (!b) stop("no memory"); blocks++; kept_bytes += n; uint8_t *at = (uint8_t *)b->d; b->root = moved(x, &at); b->size = n; b->live = 1; return b; }
FNU __attribute__((noinline)) void holdIt(Task *t, V *s) {
  for (Block *b = t->own; b; b = b->next) if (b->root == *s) { b->live = 1; return; }
  Block *b = block(*s); b->next = t->own; t->own = b; *s = b->root;
}
INL void hold(Task *t, V *s) { if (!(*s & 1) && !always(*s)) holdIt(t, s); }
INL void holdH(Task *t, H *h) { hold(t, &h->rest); hold(t, &h->val); }
// After all that is needed was held: the rest goes.
INL void letGo(Task *t) { Block **p = &t->own; while (*p) { Block *b = *p; if (b->live) { b->live = 0; p = &b->next; } else { *p = b->next; free(b); } } }

/* Cells. The program owns what is in them. What was in one is free when the task that changed it is done with its turn. */
static Block *dying;
typedef struct { V v; Block *b; } Cell;

/* What is open. Epoll is asked once for each, and only tells changes. So we know what is ready without asking Linux again. */
typedef struct { Task *who; uint8_t want, on, r, w, hup; } Fd;
static Fd *fds; static uint32_t nfds; static int ep; static uint64_t lastNow;
INL uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return lastNow = t.tv_sec * 1000ull + t.tv_nsec / 1000000; }
INL uint64_t clockMs(void) { struct timespec t; clock_gettime(CLOCK_REALTIME, &t); return t.tv_sec * 1000ull + t.tv_nsec / 1000000; }
INL int opened(int fd) { if (fd >= 0) { if ((uint32_t)fd >= nfds) stop("too many open files"); fds[fd] = (Fd){0}; } return fd; }
INL int passing(int e) { return e == EAGAIN || e == EINTR; }
INL int isReady(int fd, int want) { Fd *f = &fds[fd]; return f->on && ((want & 1 && f->r) || (want & 2 && f->w)); }
// 0, or the error. EPERM is a file: always ready.
INL int watch(int fd) { Fd *f = &fds[fd]; if (f->on) return 0; struct epoll_event e = { .events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, .data.fd = fd }; if (epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e)) return errno; f->on = 1; return 0; }
// A piece: 0 data, 1 the end, 2 nothing yet, 3 an error.
INL int pull(int fd, V most, V *data, int *e) {
  Fd *f = &fds[fd]; if (f->on && !f->r) return 2;
  uint64_t n = U(most); n = n > 65536 ? 65536 : n ? n : 1; Buf *b = buffer(n); ssize_t k = recv(fd, b->d, n, 0);
  if (k < 0) { *e = errno; here.at = (uint8_t *)b; if (passing(*e)) { if (*e == EAGAIN) f->r = 0; return 2; } return 3; }
  // Less than asked for: there was no more. Epoll tells if something comes.
  if ((uint64_t)k < n && !f->hup) f->r = 0;
  here.at = b->d + UP(k); b->cap = UP(k); b->used = k; if (!k) return 1; *data = view(b->d, k, b); return 0;
}
// 0 all, 1 a part, 2 an error. What is left is in the handle.
INL int push(H *h, V data, uint64_t from, int *e) {
  Fd *f = &fds[h->fd]; uint64_t s = B(data)->size;
  if (f->on && !f->w && from) { h->rest = data; h->from = from; return 1; }
  ssize_t n = send(h->fd, B(data)->d + from, s - from, MSG_NOSIGNAL);
  if (n < 0) { *e = errno; if (!passing(*e)) return 2; n = 0; if (*e == EAGAIN) f->w = 0; }
  if (from + n >= s) { h->rest = E; h->from = 0; return 0; }
  h->rest = data; h->from = from + n; return 1;
}
INL void shut(int fd) { fds[fd].who = 0; fds[fd].on = 0; close(fd); }

/* Tasks. */
static Task *all, *spare, *first, *last; static uint64_t bound = NEVER, tasks; static uint32_t watchers[64];
INL void later(Task *t, int why) { t->why = why; t->queued = 1; t->next = 0; if (last) last->next = t; else first = t; last = t; }
FNU Task *fresh(void) { Task *t = spare; if (t) spare = t->next; else { t = calloc(1, sizeof *t); if (!t) stop("no memory"); } t->own = 0; t->deadline = NEVER; t->fd = -1; t->mask = 0; t->queued = 0; t->before = 0; t->behind = all; if (all) all->before = t; all = t; tasks++; return t; }
FNU void gone(Task *t) { letGo(t); if (t->before) t->before->behind = t->behind; else all = t->behind; if (t->behind) t->behind->before = t->before; t->next = spare; spare = t; tasks--; }
INL void park(Task *t, int pc, uint64_t deadline) { t->pc = pc; t->deadline = deadline; if (deadline < bound) bound = deadline; }
INL void parkFd(Task *t, int fd, int want) { t->fd = fd; fds[fd].who = t; fds[fd].want = want; }
INL void parkCells(Task *t, uint64_t mask) { t->mask = mask; for (uint64_t m = mask; m; m &= m - 1) watchers[__builtin_ctzll(m)]++; }
// Who waits for one of these cells looks again.
FNU void news(uint64_t bits) { int any = 0; for (uint64_t m = bits; m; m &= m - 1) any |= watchers[__builtin_ctzll(m)]; if (!any) return; for (Task *t = all; t; t = t->behind) if (t->mask & bits && !t->queued) later(t, NEWS); }
FNU void setCell(Cell *c, V v) { if (c->v == v) return; if (c->b) { c->b->next = dying; dying = c->b; c->b = 0; } if (!(v & 1) && !always(v)) { c->b = block(v); v = c->b->root; } c->v = v; }
static uint32_t rounds;
INL int tired(void) { return ++rounds > 64 || here.now != here.first; }
static void run(Task *t, int why);
INL void resume(Task *t, int why) {
  if (t->fd >= 0) { fds[t->fd].who = 0; t->fd = -1; }
  if (t->mask) { for (uint64_t m = t->mask; m; m &= m - 1) watchers[__builtin_ctzll(m)]--; t->mask = 0; }
  t->deadline = NEVER; t->queued = 0; rounds = 0; turns_all++;
  run(t, why);
  while (dying) { Block *b = dying; dying = b->next; free(b); }
  again();
}
#ifdef COUNT
#include <signal.h>
static uint64_t loops; static void tell(int x) { (void)x; fprintf(stderr, "blocks %lu, bytes kept %lu, turns %lu, chunks %lu, copied places %lu, tasks %lu, waits of epoll %lu\n", blocks, kept_bytes, turns_all, chunks, copies, tasks, loops); }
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
      if (e & (EPOLLRDHUP | EPOLLHUP | EPOLLERR)) f->hup = 1, f->r = 1; if (e & EPOLLIN) f->r = 1; if (e & (EPOLLOUT | EPOLLHUP | EPOLLERR)) f->w = 1;
      Task *t = f->who; if (t && !t->queued && ((f->want & 1 && f->r) || (f->want & 2 && f->w))) resume(t, READY);
    }
    if (bound != NEVER && now() >= bound) {
      uint64_t at = lastNow, next = NEVER;
      for (Task *t = all; t; t = t->behind) if (!t->queued) { if (t->deadline <= at) later(t, LATE); else if (t->deadline < next) next = t->deadline; }
      bound = next;
    }
  }
}
FNU void begin(void) {
  struct rlimit r; getrlimit(RLIMIT_NOFILE, &r); nfds = r.rlim_cur > 1 << 20 ? 1 << 20 : r.rlim_cur;
  fds = mmap(0, nfds * sizeof *fds, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); ep = epoll_create1(EPOLL_CLOEXEC); if (fds == MAP_FAILED || ep < 0) stop("epoll");
  void *o = stay(); leave(o); here.at = here.end = 0; more(&here, 8); again();
}
