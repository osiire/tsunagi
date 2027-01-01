// lineload PORT CONNS SECONDS get|set|mix NAMES: each connection sends one line and waits for the answer, for `Store`. First all names get a text of 100 bytes.
#include <arpa/inet.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }
static int dial(int port) { int s = socket(AF_INET, SOCK_STREAM, 0); struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK) }; if (connect(s, (void *)&a, sizeof a)) { perror("connect"); exit(1); } return s; }
static char xs[101]; static uint32_t seed = 7; static uint32_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5; }
static int line(char *b, int kind, int names) { int n = rnd() % names; if (kind == 2) kind = rnd() % 10 == 0; return kind ? sprintf(b, "set name%d %s\n", n, xs) : sprintf(b, "get name%d\n", n); }
static float *took; static int cmp(const void *a, const void *b) { float x = *(float *)a, y = *(float *)b; return x < y ? -1 : x > y; }
int main(int c, char **v) {
  int port = atoi(v[1]), conns = atoi(v[2]), names = atoi(v[5]), kind = v[4][0] == 'g' ? 0 : v[4][0] == 's' ? 1 : 2; double secs = atof(v[3]); memset(xs, 'x', 100);
  { int s = dial(port); char *b = malloc(names * 130ul + 1), *p = b; for (int i = 0; i < names; i++) p += sprintf(p, "set name%d %s\n", i, xs); char r[65536]; size_t got = 0, sent = 0, all = p - b;
    while (got < 3ul * names) { if (sent < all) { size_t k = all - sent > 60000 ? 60000 : all - sent; k = write(s, b + sent, k); sent += k; } ssize_t k = recv(s, r, sizeof r, sent < all ? MSG_DONTWAIT : 0); if (k > 0) got += k; else if (k == 0) exit(1); } close(s); free(b); }
  // Three processes, as one is not fast enough for a server with four threads. The median is that of the last.
  int mine = 0, pipes[2]; if (pipe(pipes)) exit(3); for (int i = 1; i < 3; i++) if (!fork()) { mine = i; seed += i * 77; break; } conns = conns / 3 + (mine < conns % 3);
  int ep = epoll_create1(0), *f = malloc(conns * 4); double *t0 = calloc(conns, 8), begin, end; took = malloc(sizeof(float) * 20000000); long n = 0; char b[300];
  for (int i = 0; i < conns; i++) { f[i] = dial(port); struct epoll_event e = { .events = EPOLLIN, .data.u32 = i }; epoll_ctl(ep, EPOLL_CTL_ADD, f[i], &e); }
  begin = now(); end = begin + secs; for (int i = 0; i < conns; i++) { int k = line(b, kind, names); t0[i] = now(); if (write(f[i], b, k) != k) exit(2); }
  while (now() < end) { struct epoll_event e[64]; int k = epoll_wait(ep, e, 64, 100); for (int j = 0; j < k; j++) { int i = e[j].data.u32; ssize_t m = read(f[i], b, sizeof b); if (m <= 0 || (b[0] != 'o' && b[0] != 'i')) { printf("bad answer\n"); return 1; } if (b[m - 1] != '\n') continue;
      double t = now(); if (n < 20000000) took[n] = t - t0[i]; n++; int q = line(b, kind, names); t0[i] = t; if (write(f[i], b, q) != q) exit(2); } }
  double s = now() - begin; double rate = n / s; if (mine) return write(pipes[1], &rate, 8) != 8; for (int i = 1; i < 3; i++) { double x; if (read(pipes[0], &x, 8) != 8) exit(4); rate += x; } qsort(took, n, 4, cmp); printf("%.0f a second, median %.2f ms, 99%% %.2f ms\n", rate, took[n / 2] * 1e3, took[n * 99 / 100] * 1e3); }
