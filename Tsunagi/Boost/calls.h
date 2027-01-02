// The single calls to Linux. They are those of `Tsunagi/Linux/sys.c`, as they stand there. Here is only what is known without asking, and which numbers are new.
#include <errno.h>
#include <poll.h>
#include <sys/epoll.h>
#include <time.h>
#if THREADS > 1
#ifdef SHAKE
static void shake(void);
#else
#define shake()
#endif
#endif
typedef struct Task Task;
#define UP(n) (((n) + 7) & ~(size_t)7)
/* What is open. Epoll is asked once for each, and only tells changes. So we know what is ready without asking Linux again. */
typedef struct Seat Seat;
enum { R = 1, W = 2, HUP = 4, NEW = 8 };   // and above them how often Epoll has told something
#if THREADS > 1
// A line of its own for each, as their neighbours may be of other threads.
typedef struct { _Alignas(64) Task *who; Seat *seat; uint32_t ev; uint8_t want, on, maybe; void *session; } Fd;
#else
typedef struct { Task *who; uint32_t ev; uint8_t want, on, maybe; void *session; } Fd;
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
INL int newFd(int fd) {
  if (fd >= 0) { if ((uint32_t)fd >= nfds) stop("too many open files"); TELL(fds[fd].on, 0); TELL(fds[fd].ev, 0); TELL(fds[fd].maybe, 0);
#if THREADS == 1
    fds[fd].who = 0;
#endif
  } return fd; }
INL int passing(int e) { return e == EAGAIN || e == EINTR; }
INL int isReady(int fd, int want) { Fd *f = &fds[fd]; return LOOK(f->on) && LOOK(f->ev) & want; }
// Nothing to get there, as we know without asking.
INL int isDry(int fd) { return LOOK(fds[fd].on) && !(LOOK(fds[fd].ev) & R); }
// `maybe`: we took as much as we asked for, and do not know whether there is more. Who waits is to be told only of what is there, so Linux is asked then.
INL int readyNow(int fd, int want) {
  Fd *f = &fds[fd]; if (!isReady(fd, want)) return 0; if (!(want & R) || !LOOK(f->maybe)) return 1;
  uint32_t seen = LOOK(f->ev); struct pollfd p = { fd, POLLIN | POLLRDHUP, 0 }; if (poll(&p, 1, 0) == 0) dry(f, seen, R); TELL(f->maybe, 0); return isReady(fd, want);
}

#define TSUNAGI_CALLS_ONLY
#include "sys.c"
#ifdef WITH_TLS
#include <dlfcn.h>
// It has names of its own that are taken here.
#pragma push_macro("FIELD")
#pragma push_macro("LOOK")
#undef FIELD
#undef LOOK
#define wrap tls_wrap
#define fail tls_fail
#define bad tls_bad
#define drop tls_drop
#define each tls_each
#define begin tls_begin
#define choose tls_choose
#define pick tls_pick
#define nothing tls_nothing
#define session tls_session
#include "tls.c"
#undef wrap
#undef fail
#undef bad
#undef drop
#undef each
#undef begin
#undef choose
#undef pick
#undef nothing
#undef session
#pragma pop_macro("LOOK")
#pragma pop_macro("FIELD")
#endif
#define RES(r) ((V)(r))
INL V ok(V x) { return ctor(1, 1, 0, (V[]){ x }); }
static pthread_mutex_t knownMutex = PTHREAD_MUTEX_INITIALIZER;
#define lockKnown() pthread_mutex_lock(&knownMutex)
#define unlockKnown() pthread_mutex_unlock(&knownMutex)
INL int errorOf(V r) { return TAG(r) ? 0 : (int)U(FIELD(r, 0)); }
INL V notYet(void) { return ctor(0, 1, 0, (V[]){ N(EAGAIN) }); }
/* What gives a new number. */
INL lean_object *note(lean_object *r) { if (TAG(RES(r))) newFd(U(FIELD(r, 0))); return r; }
INL lean_object *note2(lean_object *r) { if (TAG(RES(r))) { newFd(U(FIELD(FIELD(r, 0), 0))); newFd(U(FIELD(FIELD(r, 0), 1))); } return r; }
#define tsunagi_linux_socket(...) note(tsunagi_linux_socket(__VA_ARGS__))
#define tsunagi_linux_open(...) note(tsunagi_linux_open(__VA_ARGS__))
#define tsunagi_linux_create(...) note(tsunagi_linux_create(__VA_ARGS__))
#define tsunagi_linux_open_dir(...) note(tsunagi_linux_open_dir(__VA_ARGS__))
#define tsunagi_linux_open_input(...) note(tsunagi_linux_open_input(__VA_ARGS__))
#define tsunagi_linux_open_data(...) note(tsunagi_linux_open_data(__VA_ARGS__))
#define tsunagi_linux_create_in(...) note(tsunagi_linux_create_in(__VA_ARGS__))
#define tsunagi_linux_spawn(...) note(tsunagi_linux_spawn(__VA_ARGS__))
#define tsunagi_linux_signals(...) note(tsunagi_linux_signals(__VA_ARGS__))
#define tsunagi_linux_udp(...) note(tsunagi_linux_udp(__VA_ARGS__))
#define tsunagi_linux_local_socket(...) note(tsunagi_linux_local_socket(__VA_ARGS__))
#define tsunagi_linux_open_terminal(...) note(tsunagi_linux_open_terminal(__VA_ARGS__))
#define tsunagi_linux_notices(...) note(tsunagi_linux_notices(__VA_ARGS__))
#define tsunagi_linux_pipe(...) note2(tsunagi_linux_pipe(__VA_ARGS__))

/* These say EAGAIN without asking Linux, if Epoll has told that nothing can be done. That answer is in the table. */
// `stream`: less than asked for means that there was no more. It is not so for a terminal, which gives one line at a time, nor for the notices of a directory, which come whole or not at all.
INL V unlessDry(int fd, uint32_t most, int stream, lean_object *(*call)(uint32_t, uint32_t)) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (isDry(fd)) return notYet();
  uint8_t *at = here.at; V r = RES(call(fd, most)); int e = errorOf(r);
  if (e) { if (e == EAGAIN) dry(f, seen, R); if ((size_t)(here.at - at) < most + 256ul) { here.at = at; r = ctor(0, 1, 0, (V[]){ N(e) }); } return r; }   // What was to be filled is free again.
  // What was not filled is free again. It is the last thing that was taken, but for the answer itself.
  Bytes *b = B(FIELD(r, 0)); uint64_t k = b->size;
  if (at == (uint8_t *)b->b && UP(k) < most) { b->b->cap = UP(k); here.at = b->d + UP(k); Bytes v = *b; V w = view(v.d, k, v.b); r = ctor(1, 1, 0, (V[]){ w }); }
  // Epoll tells if something comes.
  if (stream && k < most && !(seen & HUP)) dry(f, seen, R); else TELL(f->maybe, 1);
  return r;
}
INL V unlessFull(int fd, V data, uint64_t sent, lean_object *(*call)(uint32_t, lean_object *, uint64_t)) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (sent && LOOK(f->on) && !(seen & W)) return notYet();
  V r = RES(call(fd, O(data), sent)); if (errorOf(r) == EAGAIN) dry(f, seen, W); return r;
}
INL V acceptNew(int fd) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (isDry(fd)) return notYet();
  V r = RES(note(tsunagi_linux_accept(fd))); if (TAG(r)) TELL(f->maybe, 1); else if (errorOf(r) == EAGAIN) dry(f, seen, R); return r;
}
// Messages come one by one, so after each there may be more.
INL V messageFrom(int fd, uint32_t most) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (isDry(fd)) return notYet();
  uint8_t *at = here.at; V r = RES(tsunagi_linux_receive_from(fd, most)); int e = errorOf(r);
  if (!e) TELL(f->maybe, 1); else { if (e == EAGAIN) dry(f, seen, R); if ((size_t)(here.at - at) < most + 256ul) { here.at = at; r = ctor(0, 1, 0, (V[]){ N(e) }); } } return r;
}
// What `sendTo` has said, which was told `seen` before.
INL lean_object *fullTo(int fd, uint32_t seen, lean_object *r) { if (errorOf(RES(r)) == EAGAIN) dry(&fds[fd], seen, W); return r; }
#ifdef WITH_TLS
// A session belongs to one connection, and ends with it.
INL void sessionOf(int fd, void *s) { void *o = fds[fd].session; if (o != s) { fds[fd].session = s; if (o) end_session(o); } }
// Certificates stay to the end, as anybody may have them: in a cell, in a letter. So the same ones are read only once. What grows is how many different ones there were.
typedef struct Known { struct Known *next; int kind; size_t n, m; void *is; uint8_t d[]; } Known;
static Known *known;
FNU V knownOr(int kind, const void *a, size_t n, const void *b, size_t m, lean_object *x, lean_object *y, lean_object *(*one)(lean_object *), lean_object *(*two)(lean_object *, lean_object *)) {
  lockKnown(); Known *k = known; while (k && !(k->kind == kind && k->n == n && k->m == m && !memcmp(k->d, a, n) && !memcmp(k->d + n, b, m))) k = k->next;
  if (k) { unlockKnown(); return ok(box64((uint64_t)k->is)); }
  V r = RES(one ? one(x) : two(x, y));
  if (TAG(r)) { k = malloc(sizeof *k + n + m); if (!k) stop("no memory"); k->kind = kind; k->n = n; k->m = m; k->is = lean_get_external_data(O(FIELD(r, 0))); memcpy(k->d, a, n); memcpy(k->d + n, b, m); k->next = known; known = k; }
  unlockKnown(); return r;
}
INL V trustOf(V pem) { return knownOr(0, B(pem)->d, B(pem)->size, "", 0, O(pem), 0, tsunagi_linux_tls_trust, 0); }
INL V identityOf(V c, V k) { return knownOr(1, B(c)->d, B(c)->size, B(k)->d, B(k)->size, O(c), O(k), 0, tsunagi_linux_tls_identity); }
INL V joinOf(V a, V b) { void *p = lean_get_external_data(O(a)), *q = lean_get_external_data(O(b)); return knownOr(2, &p, sizeof p, &q, sizeof q, O(a), O(b), 0, tsunagi_linux_tls_join); }
#define tsunagi_linux_tls_trust(a) O(trustOf((V)(a)))
#define tsunagi_linux_tls_identity(a, b) O(identityOf((V)(a), (V)(b)))
#define tsunagi_linux_tls_join(a, b) O(joinOf((V)(a), (V)(b)))
#else
INL void sessionOf(int fd, void *s) { (void)fd; (void)s; }
#endif
INL V closeOld(int fd) {
  sessionOf(fd, 0);
#if THREADS == 1
  fds[fd].who = 0;
#endif
  TELL(fds[fd].on, 0); return RES(tsunagi_linux_close(fd));
}
INL void shut(int fd) { closeOld(fd); }
#define tsunagi_linux_recv(fd, most) O(unlessDry(fd, most, 1, tsunagi_linux_recv))
#define tsunagi_linux_read(fd, most) O(unlessDry(fd, most, 0, tsunagi_linux_read))
#define tsunagi_linux_send(fd, data, sent) O(unlessFull(fd, (V)(data), sent, tsunagi_linux_send))
#define tsunagi_linux_write_pipe(fd, data, sent) O(unlessFull(fd, (V)(data), sent, tsunagi_linux_write_pipe))
#define tsunagi_linux_accept(fd) O(acceptNew(fd))
#define tsunagi_linux_receive_from(fd, most) O(messageFrom(fd, most))
#define tsunagi_linux_send_to(fd, ...) ({ int to_ = (fd); uint32_t seen_ = LOOK(fds[to_].ev); fullTo(to_, seen_, tsunagi_linux_send_to(to_, __VA_ARGS__)); })
#define tsunagi_linux_close(fd) O(closeOld(fd))
#define lean_io_mono_ms_now() O(N(now()))
/* Two that Lean answers with functions of its own. What the program was started with: it is what Linux shows in /proc/self/cmdline. The error is the one of `Sys.arguments`. */
static char **given; static int ngiven;
FNU V textOf(const char *s) { uint64_t n = strlen(s); Buf *b = buffer(n); memcpy(b->d, s, n); b->used = n; return view(b->d, n, b); }
FNU V p_Tsunagi_Linux_Sys_arguments(V w) { V l = N(0); for (int i = ngiven; i-- > 0;) { V x = textOf(given[i]); if (!p_ByteArray_validateUTF8(x)) return RES(wrap(0, lean_box_uint32(84))); l = ctor(1, 2, 0, (V[]){ x, l }); } return RES(wrap(1, O(l))); }
// A value that is no text is as if it were not there.
FNU lean_object *lean_io_getenv(lean_object *name) {
  Bytes *b = B(name); char n[256]; if (b->size >= sizeof n) return O(N(0)); memcpy(n, b->d, b->size); n[b->size] = 0;
  const char *s = getenv(n); if (!s) return O(N(0)); V x = textOf(s); return p_ByteArray_validateUTF8(x) ? O(ctor(1, 1, 0, (V[]){ x })) : O(N(0));
}
