// The work of one request as it was generated, under a loop written by hand: how far one could come if the steps of a program cost nothing.
#define _GNU_SOURCE
#include "one.c"
#include <sys/epoll.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <unistd.h>
#include <time.h>
int main(void) { int one = 1, s = socket(AF_INET, SOCK_STREAM, 0), e = epoll_create1(0); struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(18391), .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
  setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one); if (bind(s, (void *)&a, sizeof a) || listen(s, 1024)) return 1;
  struct epoll_event x = { .events = EPOLLIN, .data.fd = s }, l[256]; epoll_ctl(e, EPOLL_CTL_ADD, s, &x); static uint8_t b[65536];
  for (;;) { int n = epoll_wait(e, l, 256, -1); for (int i = 0; i < n; i++) { int f = l[i].data.fd;
    if (f == s) { int d = accept(s, 0, 0); setsockopt(d, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one); x.data.fd = d; epoll_ctl(e, EPOLL_CTL_ADD, d, &x); continue; }
    ssize_t k = read(f, b, sizeof b); if (k <= 0) { close(f); continue; }
    again(); Bytes v = { TEXT, 0, k, b, 0 }; Bytes *r = (Bytes *)f_Own_one((V)&v, N(time(0))); if (write(f, r->d, r->size) != (ssize_t)r->size) close(f); } } }
