// For tests only, with LD_PRELOAD: another /etc/resolv.conf and an empty /etc/hosts, and another port in place of 53, so that a server for
// names can be tried without the rights of root. The program itself has no way to be told such a thing. See `names` in build.py.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dlfcn.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

// The port is at the same place for IPv4 and IPv6.
static const struct sockaddr *moved(const struct sockaddr *a, socklen_t n, struct sockaddr_in6 *new, int from, int to) {
  if (!a || (a->sa_family != AF_INET && a->sa_family != AF_INET6) || n > sizeof *new || ((const struct sockaddr_in *)a)->sin_port != htons(from)) return a;
  memcpy(new, a, n);
  new->sin6_port = htons(to);
  return (struct sockaddr *)new;
}
static int port(void) { return atoi(getenv("TEST_NAMES_PORT")); }

long syscall(long number, ...) {
  static long (*real)(long, ...);
  if (!real) real = dlsym(RTLD_NEXT, "syscall");
  va_list l;
  long a[6];
  va_start(l, number);
  for (int i = 0; i < 6; i++) a[i] = va_arg(l, long);
  va_end(l);
  if (number == SYS_openat2 && !strcmp((char *)a[1], "/etc/resolv.conf")) a[1] = (long)getenv("TEST_NAMES_FILE");
  if (number == SYS_openat2 && !strcmp((char *)a[1], "/etc/hosts")) a[1] = (long)"/dev/null";
  return real(number, a[0], a[1], a[2], a[3], a[4], a[5]);
}
ssize_t sendto(int fd, const void *b, size_t n, int flags, const struct sockaddr *a, socklen_t size) {
  struct sockaddr_in6 new;
  return syscall(SYS_sendto, fd, b, n, flags, moved(a, size, &new, 53, port()), size);
}
ssize_t recvfrom(int fd, void *b, size_t n, int flags, struct sockaddr *a, socklen_t *size) {
  ssize_t r = syscall(SYS_recvfrom, fd, b, n, flags, a, size);
  struct sockaddr_in6 new;
  if (r >= 0 && a && moved(a, *size, &new, port(), 53) != a) memcpy(a, &new, *size);
  return r;
}
int connect(int fd, const struct sockaddr *a, socklen_t size) {
  struct sockaddr_in6 new;
  return syscall(SYS_connect, fd, moved(a, size, &new, 53, port()), size);
}
