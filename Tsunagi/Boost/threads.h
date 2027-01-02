// Tasks with several threads. Included by `tasks.h`.
//
// A seat has its own Epoll, its own list of what is ready, and its own tasks, which stay with it. Just one thread sits on it at a time, so nothing of that needs a lock.
// If a task calculates for long, a guard gives the seat to another thread, and who was sitting there only brings its task to the end of its turn. So the others of that seat are not held up.
// What comes from elsewhere comes as mail: new tasks, tasks that were waiting for a cell, and those whose thread has lost its seat.
// The cells have one lock for all. What is read out of them is used after it too. So a place is only taken again when each thread has come to the end of the turn in which it may have seen it.
#include <stdatomic.h>
#include <sys/eventfd.h>
enum { MOST = 2 * THREADS, TICK = 2000000 };   // threads, and nanoseconds: who has the same turn at two looks in a row loses the seat
typedef struct Mind Mind;
struct Seat { _Alignas(128) uint64_t state; /* odd: in a turn */ Task *running, *all, *first, *last; uint64_t bound; int ep, bell; _Alignas(128) Task *mail; int asleep; _Alignas(128) int tasks; };
struct Mind { _Alignas(128) uint64_t turn; /* odd: may look at what it has read out of a cell */ Seat *seat; pthread_cond_t cond; Mind *next; };
static Seat seats[THREADS]; static Mind minds[MOST]; static int nminds;
static OWN Seat *sitting; static OWN Mind *me; static OWN Task *spare, *woken; static OWN uint32_t rounds;
static Task *main_;

// For tests: a short wait now and then where another thread could come in between.
#ifdef SHAKE
FNU __attribute__((noinline)) void shake(void) { static OWN uint32_t x; if (!x) x = (uint32_t)(uintptr_t)&x | 1; x ^= x << 13; x ^= x >> 17; x ^= x << 5; if (x % SHAKE == 0) usleep(x / 64 % 300); }
#endif

/* The locks of the cells. What a function looks at or waits for is all in one group. */
typedef struct { _Alignas(128) int lock; _Alignas(128) Task *waiters; } Group; static Group groups[NCELLS + 1];
INL void lock(int g) { lockAt(&groups[g].lock); locked = 1 + g; }
INL void unlock(int g) { locked = 0; unlockAt(&groups[g].lock); }
INL int groupFor(uint64_t mask) { return groupOf[__builtin_ctzll(mask)]; }

/* Mail. It may come from any thread, and who sleeps is woken. */
enum { REST = 100 };
FNU void post(Task *t, int why) {
  shake(); Seat *s = t->seat; t->letter = why;   // A field of its own: the seat may be saying meanwhile that the time of the task is over.
  Task *o = __atomic_load_n(&s->mail, __ATOMIC_RELAXED); do t->mail = o; while (!__atomic_compare_exchange_n(&s->mail, &o, t, 1, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED));
  if (__atomic_load_n(&s->asleep, __ATOMIC_SEQ_CST) && __atomic_exchange_n(&s->asleep, 0, __ATOMIC_SEQ_CST)) { uint64_t one = 1; ssize_t k = write(s->bell, &one, 8); (void)k; }
}
static void hasLetter(Task *t) { post(t, NEWS); }
// Who waits for one of these cells looks again. They are told when the lock is free.
FNU void news(uint64_t bits) {
  int any = 0; for (uint64_t m = bits; m; m &= m - 1) any |= C[__builtin_ctzll(m)].watchers; if (!any) return;
  Group *g = &groups[groupFor(bits)]; for (Task *t = g->waiters, *n; t; t = n) { n = t->near; if (!(t->mask & bits)) continue;
    if (t->far) t->far->near = n; else g->waiters = n; if (n) n->far = t->far; t->listed = 0; for (uint64_t m = t->mask; m; m &= m - 1) C[__builtin_ctzll(m)].watchers--; t->mail = woken; woken = t; }
}
FNU __attribute__((noinline)) void wake(void) { while (woken) { Task *t = woken; woken = t->mail; post(t, NEWS); } }
#define LOCK(g) lock(g)
#define UNLOCK(g) do { unlock(g); if (woken) wake(); } while (0)
INL uint64_t SEEN(uint64_t mask) { uint64_t n = 0; for (uint64_t m = mask; m; m &= m - 1) n += C[__builtin_ctzll(m)].version; return n; }

/* What the steps say. They only write it down in the task, as the seat may be another's by then. */
INL void yield(Task *t, int why) { t->again = 1; t->why = why; }
INL void park(Task *t, int pc, uint64_t deadline) { t->pc = pc; t->deadline = deadline; }
INL void parkFd(Task *t, int fd, int want) { t->fd = fd; t->want = want; }
INL void parkCells(Task *t, uint64_t mask, uint64_t seen) { t->mask = mask; t->seen = seen; t->waiting = 1; }
INL void parkBox(Task *t, int box) { t->box = box; t->waiting = 1; }
INL void over(Task *t) { letGo(t); t->done = 1; }
FNU Task *fresh(void) { Task *t = spare; if (t) spare = t->next; else { t = calloc(1, sizeof *t); if (!t) stop("no memory"); } t->own = 0; t->deadline = NEVER; t->fd = t->box = -1; t->mask = 0; t->queued = t->waiting = t->listed = t->again = t->done = t->known = 0; return t; }
// It goes to the seat with the fewest tasks, and to this one if there are not fewer elsewhere.
FNU void started(Task *t) {
  Seat *s = sitting; int few = __atomic_load_n(&s->tasks, __ATOMIC_RELAXED); for (int i = 0; i < THREADS; i++) { int n = __atomic_load_n(&seats[i].tasks, __ATOMIC_RELAXED); if (n < few) { few = n; s = &seats[i]; } }
  __atomic_fetch_add(&s->tasks, 1, __ATOMIC_RELAXED); t->seat = s; post(t, GO);
}
INL int tired(void) { return ++rounds > 64 || here.now != here.first; }
static int watch(int fd) {
  Fd *f = &fds[fd]; Seat *s = sitting; int on = LOOK(f->on); if (on && LOOK(f->seat) == s) return 0;
  // It was with another task. Epoll tells again what is there when it is added.
  if (on) epoll_ctl(f->seat->ep, EPOLL_CTL_DEL, fd, 0);
  // Said before Epoll knows of it: the seat may be another's already, who would pass over news of what is not on.
  TELL(f->seat, s); TELL(f->on, 1); struct epoll_event e = { .events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, .data.fd = fd }; if (epoll_ctl(s->ep, EPOLL_CTL_ADD, fd, &e)) { int e1 = errno; TELL(f->on, 0); return e1; } return 0;
}

/* The marks, as with one thread, but under the lock and with one thing more: when all are made, new things still get one,
   until all those who were in a turn have ended it. They may have seen what has none, and may even bring it back into the cell. Then it gets its mark, and they are waited for anew. */
// One cell, by who has its lock. Whether there is more to do.
FNU int marks(int i) {
  Cell *c = &C[i]; if (!c->marking && c->since <= SLACK) return 0;
  if (!c->marking) { c->marking = 1; c->marked = 0; c->resting = 0; c->step = c->since; shade(c, c->v); }
  size_t n = c->since; c->step = n - c->step; markSome(c, MARKS); c->step = n;
  if (c->ntodo) return 1;
  if (!c->then) { c->then = calloc(MOST, 8); if (!c->then) stop("no memory"); }
  if (!c->resting) { c->resting = 1; for (int k = 0; k < MOST; k++) c->then[k] = LOOK(minds[k].turn); }
  int wait = 0; for (int k = 0; k < MOST && !wait; k++) if (c->then[k] & 1) { if (LOOK(minds[k].turn) == c->then[k]) wait = 1; else c->then[k] = 0; }
  if (wait) return 1; cycleDone(c); return 0;
}
FNU void tidy(void) {
  uint64_t more = __atomic_load_n(&dirty, __ATOMIC_RELAXED); if (!more) return;
  more = __atomic_exchange_n(&dirty, 0, __ATOMIC_RELAXED);
  for (uint64_t m = more; m; m &= m - 1) { int i = __builtin_ctzll(m); lock(groupOf[i]); if (!marks(i)) more &= ~(1ull << i); unlock(groupOf[i]); }
  if (more) __atomic_fetch_or(&dirty, more, __ATOMIC_RELAXED);
}


/* What follows is done by who sits there. */
INL void later(Seat *s, Task *t, int why) { t->why = why; t->queued = 1; t->next = 0; if (s->last) s->last->next = t; else s->first = t; s->last = t; }
INL void know(Seat *s, Task *t) { if (t->known) return; t->known = 1; t->before = 0; t->behind = s->all; if (s->all) s->all->before = t; s->all = t; }
INL void forget(Seat *s, Task *t) { if (!t->known) return; t->known = 0; if (t->before) t->before->behind = t->behind; else s->all = t->behind; if (t->behind) t->behind->before = t->before; }
// The turn of a task is over. Now it waits where it has said.
FNU void rest(Seat *s, Task *t) {
  shake();
  if (t->done) { forget(s, t); if (t == main_) QUIT(0); __atomic_fetch_sub(&s->tasks, 1, __ATOMIC_RELAXED); t->next = spare; spare = t; return; }
  know(s, t); if (t->again) { t->again = 0; later(s, t, t->why); return; }
  if (t->deadline < s->bound) s->bound = t->deadline;
  int ready = 0;
  if (t->fd >= 0) { Fd *f = &fds[t->fd]; TELL(f->want, t->want); TELL(f->who, t); ready = isReady(t->fd, t->want); }
  if (t->box >= 0) {
    Box *b = &boxes[t->box]; lockAt(&b->lock); if (b->first) { unlockAt(&b->lock); t->waiting = 0; later(s, t, NEWS); return; }
    b->waiter = t; t->listed = 1; unlockAt(&b->lock);
  } else if (t->waiting) {
    int g = groupFor(t->mask); Task **waiters = &groups[g].waiters; lock(g);
    if (SEEN(t->mask) != t->seen) { t->waiting = 0; unlock(g); later(s, t, NEWS); return; }
    t->listed = 1; t->far = 0; t->near = *waiters; if (*waiters) (*waiters)->far = t; *waiters = t; for (uint64_t m = t->mask; m; m &= m - 1) C[__builtin_ctzll(m)].watchers++;
    unlock(g);
  }
  if (ready) later(s, t, READY);
}
static void run(Task *t, int why);
// Whether the seat is still ours.
INL int resume(Seat *s, Task *t, int why) {
  t->queued = 0; if (t->fd >= 0) { TELL(fds[t->fd].who, 0); t->fd = -1; }
  if (t->waiting && t->box >= 0) {
    Box *b = &boxes[t->box]; lockAt(&b->lock); int on = t->listed; if (on) { b->waiter = 0; t->listed = 0; } unlockAt(&b->lock); if (!on) return 1;   // As below.
    t->waiting = 0;
  }
  if (t->waiting) {
    int g = groupFor(t->mask); lock(g); int on = t->listed;
    if (on) { if (t->far) t->far->near = t->near; else groups[g].waiters = t->near; if (t->near) t->near->far = t->far; t->listed = 0; for (uint64_t m = t->mask; m; m &= m - 1) C[__builtin_ctzll(m)].watchers--; }
    unlock(g); if (!on) return 1;   // News of a cell is in the mail already, and with it the task goes on.
    t->waiting = 0;
  }
  t->deadline = NEVER; t->box = -1; rounds = 0; s->running = t;
  uint64_t k = LOOK(s->state) + 1; __atomic_store_n(&me->turn, me->turn + 1, __ATOMIC_RELAXED); TELL(s->state, k);
  run(t, why);
  again(); TELL(me->turn, me->turn + 1);
  int ours = __atomic_compare_exchange_n(&s->state, &k, k + 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
  if (ours) rest(s, t); else post(t, REST);
  tidy(); return ours;
}
FNU void letters(Seat *s) {
  Task *l = __atomic_exchange_n(&s->mail, 0, __ATOMIC_ACQUIRE), *o = 0; while (l) { Task *n = l->mail; l->mail = o; o = l; l = n; }
  while (o) { Task *t = o; o = t->mail;
    if (t->letter == REST) rest(s, t); else if (t->letter == NEWS) { t->waiting = 0; if (!t->queued) later(s, t, NEWS); } else { know(s, t); later(s, t, t->letter); } }
}

/* The guard. It sleeps if all do. */
static pthread_mutex_t doors = PTHREAD_MUTEX_INITIALIZER; static Mind *idle; static int guardSleeps; static uint64_t handedOver;
static void *mindOf(void *m);
FNU int startThread(void *(*f)(void *), void *a) { pthread_attr_t t; pthread_t p; pthread_attr_init(&t); pthread_attr_setstacksize(&t, (size_t)1 << 30); pthread_attr_setdetachstate(&t, PTHREAD_CREATE_DETACHED); int e = pthread_create(&p, &t, f, a); pthread_attr_destroy(&t); return !e; }
// Gives a seat whose turn is still `k` to a thread that has none.
FNU void giveAway(Seat *s, uint64_t k) {
  pthread_mutex_lock(&doors);
  if ((idle || nminds < MOST) && __atomic_compare_exchange_n(&s->state, &k, k + 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
    forget(s, s->running); s->running = 0; handedOver++;
    Mind *m = idle; if (m) { idle = m->next; m->seat = s; pthread_cond_signal(&m->cond); } else { m = &minds[nminds++]; m->seat = s; if (!startThread(mindOf, m)) stop("no thread"); }
  }
  pthread_mutex_unlock(&doors);
}
static void *guard(void *x) {
  uint64_t last[THREADS] = {0}; int quiet = 0;
  for (;;) {
    struct timespec t = { 0, TICK }; nanosleep(&t, 0);
    int busy = 0; for (int i = 0; i < THREADS; i++) { uint64_t k = LOOK(seats[i].state); if (k & 1 && k == last[i]) giveAway(&seats[i], k); last[i] = k; busy |= !__atomic_load_n(&seats[i].asleep, __ATOMIC_SEQ_CST); }
    quiet = busy ? 0 : quiet + 1; if (quiet < 50) continue;
    clearOut();
    __atomic_store_n(&guardSleeps, 1, __ATOMIC_SEQ_CST);
    busy = 0; for (int i = 0; i < THREADS; i++) busy |= !__atomic_load_n(&seats[i].asleep, __ATOMIC_SEQ_CST);
    if (busy) __atomic_store_n(&guardSleeps, 0, __ATOMIC_SEQ_CST); else while (__atomic_load_n(&guardSleeps, __ATOMIC_SEQ_CST)) futex(&guardSleeps, FUTEX_WAIT, 1);
    quiet = 0;
  }
  return 0;
}
// Until the seat is another's.
FNU void sit(Seat *s) {
  sitting = s; ep = s->ep; lastNow = 0; now(); struct epoll_event l[256];
  for (;;) {
    if (__atomic_load_n(&s->mail, __ATOMIC_RELAXED)) letters(s);
    Task *end = s->last; while (s->first) { Task *t = s->first; s->first = t->next; if (!s->first) s->last = 0; if (!resume(s, t, t->why)) return; if (t == end) break; }
    uint64_t n0 = s->first || s->bound == NEVER ? 0 : now(); int ms = s->first ? 0 : s->bound == NEVER ? 60000 : s->bound <= n0 ? 0 : s->bound - n0 > 60000 ? 60000 : (int)(s->bound - n0), sleeps = ms != 0;
    if (sleeps) { shake(); __atomic_exchange_n(&s->asleep, 1, __ATOMIC_SEQ_CST); if (__atomic_load_n(&s->mail, __ATOMIC_SEQ_CST)) ms = 0; }
    shake(); int n = epoll_wait(s->ep, l, 256, ms);
    if (sleeps) { __atomic_exchange_n(&s->asleep, 0, __ATOMIC_SEQ_CST); if (__atomic_load_n(&guardSleeps, __ATOMIC_SEQ_CST) && __atomic_exchange_n(&guardSleeps, 0, __ATOMIC_SEQ_CST)) futex(&guardSleeps, FUTEX_WAKE, 1); }
    // All of it is written down first, as the seat may be another's after any turn.
    for (int i = 0; i < n; i++) {
      int fd = l[i].data.fd; if (fd == s->bell) continue; Fd *f = &fds[fd]; if (!LOOK(f->on) || LOOK(f->seat) != s) continue;
      told(f, bitsOf(l[i].events)); Task *t = LOOK(f->who); if (t && LOOK(t->seat) == s && t->fd == fd && !t->queued && LOOK(f->want) & LOOK(f->ev)) later(s, t, READY);
    }
    if (s->bound != NEVER && now() >= s->bound) {
      uint64_t at = lastNow, next = NEVER;
      for (Task *t = s->all; t; t = t->behind) if (!t->queued) { if (t->deadline <= at) later(s, t, LATE); else if (t->deadline < next) next = t->deadline; }
      s->bound = next;
    }
  }
}
static void *mindOf(void *x) {
  me = x; pthread_cond_init(&me->cond, 0); pthread_mutex_lock(&doors);
  for (;;) { Seat *s = me->seat; pthread_mutex_unlock(&doors); sit(s); pthread_mutex_lock(&doors); me->seat = 0; me->next = idle; idle = me; while (!me->seat) pthread_cond_wait(&me->cond, &doors); }
  return 0;
}
#ifdef COUNT
#include <signal.h>
static void tell(int x) { uint64_t n = 0; for (int i = 0; i < THREADS; i++) n += LOOK(seats[i].state) / 2; fprintf(stderr, "blocks %lu, bytes kept %lu, turns %lu, chunks %lu, copied places %lu, copied of cells unasked %lu, moved into cells %lu, gone through %lu times, seats given away %lu, threads %d\n", blocks, kept_bytes, n, chunks, copies, unasked, movedIn(), cycles, handedOver, nminds); for (int i = 0; i < THREADS; i++) fprintf(stderr, "seat %d: %lu turns, %d tasks\n", i, LOOK(seats[i].state) / 2, LOOK(seats[i].tasks));
#ifdef SHOW
  fprintf(stderr, "guard sleeps %d, minds without a seat %d\n", LOOK(guardSleeps), idle != 0);
  for (int g = 0; g < NCELLS; g++) for (Task *t = groups[g].waiters; t; t = t->near) fprintf(stderr, "waits for cells: %p mask %lx seen %lu now %lu\n", (void *)t, t->mask, t->seen, SEEN(t->mask));
  for (int i = 0; i < THREADS; i++) { Seat *s = &seats[i]; fprintf(stderr, "seat %d: state %lu asleep %d mail %p first %p bound %ld\n", i, s->state, s->asleep, (void *)s->mail, (void *)s->first, (long)(s->bound - now()));
    for (Task *t = s->all; t; t = t->behind) fprintf(stderr, "  task %p pc %d fd %d want %d waiting %d listed %d queued %d deadline %ld; who is it %d ev %u on %d its seat %ld\n", (void *)t, t->pc, t->fd, t->want, t->waiting, t->listed, t->queued, (long)(t->deadline - lastNow), t->fd < 0 ? -1 : fds[t->fd].who == t, t->fd < 0 ? 0 : fds[t->fd].ev, t->fd < 0 ? 0 : fds[t->fd].on, t->fd < 0 ? -1 : (long)(fds[t->fd].seat - seats)); }
#endif
}
#endif
// `main` has been made and put into the mail of the first seat.
FNU void loop(void) {
#ifdef COUNT
  signal(SIGUSR1, tell);
#endif
  pthread_mutex_lock(&doors); nminds = THREADS; for (int i = 0; i < THREADS; i++) { minds[i].seat = &seats[i]; if (!startThread(mindOf, &minds[i])) stop("no thread"); } pthread_mutex_unlock(&doors);
  guard(0);
}
FNU void later0(Task *t) { main_ = t; t->seat = &seats[0]; seats[0].tasks = 1; post(t, GO); }
FNU void seatsBegin(void) { for (int i = 0; i < THREADS; i++) { Seat *s = &seats[i]; s->bound = NEVER; s->ep = epoll_create1(EPOLL_CLOEXEC); s->bell = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK); struct epoll_event e = { .events = EPOLLIN | EPOLLET, .data.fd = s->bell }; if (s->ep < 0 || s->bell < 0 || epoll_ctl(s->ep, EPOLL_CTL_ADD, s->bell, &e)) stop("epoll"); } }
