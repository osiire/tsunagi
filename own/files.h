// Files, signals, and what the program uses. They do the same as `Tsunagi/Linux/Files.lean` and `sys.c`, call for call. Included by `tasks.h`.
#include <linux/openat2.h>
#include <pthread.h>
#include <signal.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/syscall.h>
enum { LOADED = 256 << 20, REG = S_IFREG };
typedef char Path[256];
// The names of files of the program are shorter than 200 bytes, by their type.
INL const char *pathOf(V name, Path p) { uint64_t n = B(name)->size; if (n > 200) stop("a name is too long"); memcpy(p, B(name)->d, n); p[n] = 0; return p; }
FNU int openAs(const char *p, uint64_t flags, uint64_t mode) { struct open_how h = { .flags = flags | O_CLOEXEC, .mode = mode, .resolve = RESOLVE_NO_MAGICLINKS | RESOLVE_BENEATH }; return syscall(SYS_openat2, AT_FDCWD, p, &h, sizeof h); }
// 0, or the error.
FNU int load(V name, V *data) {
  Path p; int fd = openAs(pathOf(name, p), O_RDONLY | O_NOCTTY | O_NONBLOCK, 0), e = 0; if (fd < 0) return errno;
  struct stat s; if (fstat(fd, &s)) e = errno; else if ((s.st_mode & S_IFMT) != REG || s.st_size > LOADED) e = EFBIG;
  if (!e) {
    Buf *b = buffer((uint64_t)s.st_size + 1);
    for (;;) {
      if (b->used == b->cap) { Buf *n = buffer(2 * b->cap + 4096); memcpy(n->d, b->d, b->used); n->used = b->used; b = n; }
      ssize_t k = read(fd, b->d + b->used, b->cap - b->used); if (k < 0) { e = errno; break; } if (!k) break;
      b->used += k; if (b->used > LOADED) { e = EFBIG; break; }
    }
    if (!e) *data = view(b->d, b->used, b);
  }
  close(fd); return e;
}
// Others see the old content or the new one. If it fails, nothing is left of the new one.
FNU int replaceVia(const char *new, const char *old, const uint8_t *d, uint64_t n) {
  int fd = openAs(new, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_NONBLOCK, 0600), e = 0; if (fd < 0) return errno;
  for (uint64_t i = 0; i < n && !e;) { ssize_t k = write(fd, d + i, n - i < 1u << 30 ? n - i : 1u << 30); if (k < 0) e = errno; else if (!k) e = EIO; else i += k; }
  if (!e && fsync(fd)) e = errno;
  if (close(fd)) return errno; if (e) return e;
  if (rename(new, old)) return errno;
  int here_ = openAs(".", O_RDONLY | O_NOCTTY | O_NONBLOCK, 0); if (here_ < 0) return errno;
  if (fsync(here_)) e = errno; close(here_); return e;
}
FNU int saveToDisk(V name, V data) {
  Path p, q; uint8_t r[4]; pathOf(name, p); if (getrandom(r, 4, 0) < 0) return errno;
  snprintf(q, sizeof q, "%s.%02x%02x%02x%02x.new", p, r[0], r[1], r[2], r[3]);
  int e = replaceVia(q, p, B(data)->d, B(data)->size); if (e) unlink(q); return e;
}
INL int openData(V name) { Path p; return opened(openAs(pathOf(name, p), O_RDWR | O_CREAT | O_NOFOLLOW | O_NONBLOCK | O_NOCTTY, 0600)); }
FNU int writeAt(int fd, uint64_t at, V data) {
  const uint8_t *d = B(data)->d; uint64_t n = B(data)->size;
  for (uint64_t i = 0; i < n;) { ssize_t k = pwrite(fd, d + i, n - i < 1u << 30 ? n - i : 1u << 30, at + i); if (k < 0) return errno; if (!k) return EIO; i += k; } return 0;
}

/* A signal can come to any thread. So a handler writes to a pipe, whose writing end is never closed: its number never belongs to anybody else. */
static int hook = -1; static pthread_mutex_t process = PTHREAD_MUTEX_INITIALIZER;
static void heard(int s) { int e = errno; char c = s; if (write(hook, &c, 1) < 0 && errno != EAGAIN) { signal(s, SIG_DFL); raise(s); } errno = e; }
FNU int openSignals(void) {
  int p[2]; if (pipe2(p, O_CLOEXEC | O_NONBLOCK) < 0) return -1;
  pthread_mutex_lock(&process);
  if (hook < 0) hook = p[1]; else { dup3(p[1], hook, O_CLOEXEC); close(p[1]); }
  struct sigaction a = { .sa_handler = heard, .sa_flags = SA_RESTART }; sigemptyset(&a.sa_mask); sigaction(SIGINT, &a, 0); sigaction(SIGTERM, &a, 0); sigaction(SIGHUP, &a, 0);
  pthread_mutex_unlock(&process); return opened(p[0]);
}
// 0 stop, 1 reload, 2 nothing yet, 3 an error, 4 somebody else in the program has opened signals after us.
FNU int nextSignal(int fd, int *e) {
  Fd *f = &fds[fd]; uint32_t seen = LOOK(f->ev); if (isDry(fd)) return 2;
  char c; ssize_t k = read(fd, &c, 1); if (k < 0) { *e = errno; if (*e == EAGAIN) dry(f, seen, R); return passing(*e) ? 2 : 3; }
  TELL(f->maybe, 1); return !k ? 4 : c == SIGHUP;
}

// Bytes that are in memory, those asked for, and how many things are open. 0, or the error.
FNU int usageNow(uint64_t *used, uint64_t *asked, uint64_t *open_) {
  int fd = open("/proc/self/statm", O_RDONLY | O_CLOEXEC); if (fd < 0) return errno;
  char b[256]; ssize_t k = read(fd, b, sizeof b - 1); int e = errno; close(fd); if (k < 0) return e; b[k] = 0;
  unsigned long a, u; if (sscanf(b, "%lu %lu", &a, &u) != 2) return EIO;
  // Since 6.2 the size of this directory is how many are open.
  struct stat s; if (stat("/proc/self/fd", &s)) return errno;
  *used = u * 4096; *asked = a * 4096; *open_ = s.st_size; return 0;
}

// For this address, as `net.listenOn` of the library wants it. Six: also over IPv4.
FNU int bindTo(int six, uint64_t high, uint64_t low, uint32_t zone, uint16_t port, int share) {
  int fd = socket(six ? AF_INET6 : AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0), off = 0, one = 1, size = 131072; if (fd < 0) return -1;
  struct sockaddr_in6 a6 = { .sin6_family = AF_INET6, .sin6_port = htons(port), .sin6_scope_id = zone }; uint64_t h[2] = { __builtin_bswap64(high), __builtin_bswap64(low) }; memcpy(&a6.sin6_addr, h, 16);
  struct sockaddr_in a4 = { .sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl((uint32_t)low) };
  if ((six && setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &off, sizeof off)) || setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) || (share && setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one))
      || setsockopt(fd, SOL_SOCKET, SO_SNDBUF, &size, sizeof size) || bind(fd, six ? (void *)&a6 : (void *)&a4, six ? sizeof a6 : sizeof a4)) { int e = errno; close(fd); errno = e; return -1; }
  return opened(fd);
}
