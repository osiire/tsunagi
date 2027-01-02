// One function for each system call: no decisions here, only the kernel's structures. Each returns
// Except.ok with the result, or Except.error with the error number.
#define _GNU_SOURCE
#include <dirent.h>
#include <endian.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <linux/landlock.h>
#include <linux/openat2.h>
#include <linux/sched.h>
#include <signal.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <netinet/in.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/file.h>
#include <sys/inotify.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/sysinfo.h>
#include <sys/timerfd.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
// glibc has it since 2.36, and Amazon Linux 2023 has 2.34.
#ifndef P_PIDFD
#define P_PIDFD 3
#endif

static lean_obj_res wrap(unsigned tag, lean_obj_arg value) {
  lean_object *r = lean_alloc_ctor(tag, 1, 0);
  lean_ctor_set(r, 0, value);
  return r;
}
static lean_obj_res failed(void) { return wrap(0, lean_box_uint32(errno)); }
static lean_obj_res number(int64_t n) { return n < 0 ? failed() : wrap(1, lean_box_uint32(n)); }

// One for IPv6 hears both kinds at `::`, also where the settings of the computer say otherwise.
static lean_obj_res ip_socket(int type, uint8_t six) {
  int fd = socket(six ? AF_INET6 : AF_INET, type | SOCK_CLOEXEC, 0), off = 0;
  if (fd >= 0 && six && setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &off, sizeof off) < 0) {
    int e = errno;
    close(fd);
    errno = e;
    return failed();
  }
  return number(fd);
}
lean_obj_res tsunagi_linux_socket(uint8_t nonblocking, uint8_t six) { return ip_socket(SOCK_STREAM | (nonblocking ? SOCK_NONBLOCK : 0), six); }

typedef struct {
  union {
    struct sockaddr any;
    struct sockaddr_in four;
    struct sockaddr_in6 six;
  };
  socklen_t size;
} address;
// An IPv4 address is in the lower half.
static address to(uint8_t six, uint64_t high, uint64_t low, uint32_t zone, uint16_t port) {
  address a = {0};
  if (six) {
    uint64_t halves[2] = {htobe64(high), htobe64(low)};
    a.six = (struct sockaddr_in6){.sin6_family = AF_INET6, .sin6_port = htons(port), .sin6_scope_id = zone};
    memcpy(&a.six.sin6_addr, halves, 16);
    a.size = sizeof a.six;
  } else {
    a.four = (struct sockaddr_in){.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(low)};
    a.size = sizeof a.four;
  }
  return a;
}
lean_obj_res tsunagi_linux_set_option(uint32_t fd, uint32_t level, uint32_t option, uint32_t value) {
  return number(setsockopt(fd, level, option, &value, sizeof value));
}
lean_obj_res tsunagi_linux_bind(uint32_t fd, uint8_t six, uint64_t high, uint64_t low, uint32_t zone, uint16_t port) {
  address a = to(six, high, low, zone, port);
  return number(bind(fd, &a.any, a.size));
}
lean_obj_res tsunagi_linux_connect(uint32_t fd, uint8_t six, uint64_t high, uint64_t low, uint32_t zone, uint16_t port) {
  address a = to(six, high, low, zone, port);
  return number(connect(fd, &a.any, a.size));
}
lean_obj_res tsunagi_linux_peer(uint32_t fd) {
  struct sockaddr_in a;
  socklen_t n = sizeof a;
  return number(getpeername(fd, (struct sockaddr *)&a, &n));
}
lean_obj_res tsunagi_linux_problem(uint32_t fd) {
  int e = 0;
  socklen_t n = sizeof e;
  if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &n) < 0) return failed();
  return number(e);
}
lean_obj_res tsunagi_linux_end_sending(uint32_t fd) { return number(shutdown(fd, SHUT_WR)); }
lean_obj_res tsunagi_linux_listen(uint32_t fd, uint32_t backlog) { return number(listen(fd, backlog)); }
lean_obj_res tsunagi_linux_set_nonblocking(uint32_t fd) { return number(fcntl(fd, F_SETFL, O_NONBLOCK)); }
lean_obj_res tsunagi_linux_accept(uint32_t fd) {
  return number(accept4(fd, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC));
}
lean_obj_res tsunagi_linux_close(uint32_t fd) { return number(close(fd)); }

static lean_obj_res bytes(ssize_t n, lean_obj_arg buffer) {
  if (n < 0) {
    lean_object *r = failed();
    lean_dec_ref(buffer);
    return r;
  }
  lean_sarray_set_size(buffer, n);
  return wrap(1, buffer);
}
lean_obj_res tsunagi_linux_recv(uint32_t fd, uint32_t most) {
  lean_object *b = lean_alloc_sarray(1, 0, most);
  return bytes(recv(fd, lean_sarray_cptr(b), most, 0), b);
}
lean_obj_res tsunagi_linux_read(uint32_t fd, uint32_t most) {
  lean_object *b = lean_alloc_sarray(1, 0, most);
  return bytes(read(fd, lean_sarray_cptr(b), most), b);
}
// Sends what comes after the first `sent` bytes.
lean_obj_res tsunagi_linux_send(uint32_t fd, b_lean_obj_arg b, uint64_t sent) {
  size_t size = lean_sarray_size(b);
  size_t from = sent < size ? sent : size;
  return number(send(fd, lean_sarray_cptr(b) + from, size - from, MSG_NOSIGNAL));
}
// The name must end with a zero byte.
lean_obj_res tsunagi_linux_open(b_lean_obj_arg name, uint8_t anywhere) {
  struct open_how how = {.flags = O_RDONLY | O_NOCTTY | O_NONBLOCK | O_CLOEXEC,
                         .resolve = RESOLVE_NO_MAGICLINKS | (anywhere ? 0 : RESOLVE_BENEATH)};
  return number(syscall(SYS_openat2, AT_FDCWD, lean_sarray_cptr(name), &how, sizeof how));
}
// Without O_NONBLOCK a pipe with this name would stop the program until somebody reads it.
lean_obj_res tsunagi_linux_create(b_lean_obj_arg name) {
  struct open_how how = {.flags = O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC,
                         .mode = 0600,
                         .resolve = RESOLVE_NO_MAGICLINKS | RESOLVE_BENEATH};
  return number(syscall(SYS_openat2, AT_FDCWD, lean_sarray_cptr(name), &how, sizeof how));
}
// Writes what comes after the first `written` bytes, at most 1 GB.
lean_obj_res tsunagi_linux_write(uint32_t fd, b_lean_obj_arg b, uint64_t written) {
  size_t size = lean_sarray_size(b);
  size_t left = written < size ? size - written : 0;
  return number(write(fd, lean_sarray_cptr(b) + (size - left), left < 1u << 30 ? left : 1u << 30));
}
lean_obj_res tsunagi_linux_rename(b_lean_obj_arg old, b_lean_obj_arg new) {
  return number(rename((char *)lean_sarray_cptr(old), (char *)lean_sarray_cptr(new)));
}
// The type bits of the mode, and the size.
lean_obj_res tsunagi_linux_stat(uint32_t fd) {
  struct stat s;
  if (fstat(fd, &s) < 0) return failed();
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint32(s.st_mode & S_IFMT));
  lean_ctor_set(pair, 1, lean_uint64_to_nat(s.st_size));
  return wrap(1, pair);
}

lean_obj_res tsunagi_linux_epoll_create(void) { return number(epoll_create1(EPOLL_CLOEXEC)); }
lean_obj_res tsunagi_linux_epoll_ctl(uint32_t epoll, uint32_t what, uint32_t fd, uint32_t events, uint64_t id) {
  struct epoll_event e = {.events = events, .data.u64 = id};
  return number(epoll_ctl(epoll, what, fd, &e));
}
// The numbers of the tasks that something has happened to.
lean_obj_res tsunagi_linux_epoll_wait(uint32_t epoll, uint32_t milliseconds) {
  struct epoll_event e[64];
  int n = epoll_wait(epoll, e, 64, milliseconds);
  if (n < 0) return failed();
  lean_object *ids = lean_alloc_array(n, n);
  for (int i = 0; i < n; i++) lean_array_set_core(ids, i, lean_uint64_to_nat(e[i].data.u64));
  return wrap(1, ids);
}
lean_obj_res tsunagi_linux_sync(uint32_t fd) { return number(fsync(fd)); }
lean_obj_res tsunagi_linux_clock(void) {
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  return wrap(1, lean_uint64_to_nat((uint64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000));
}
lean_obj_res tsunagi_linux_print(b_lean_obj_arg b) { return number(write(2, lean_sarray_cptr(b), lean_sarray_size(b))); }

lean_obj_res tsunagi_linux_write_pipe(uint32_t fd, b_lean_obj_arg b, uint64_t sent) { return tsunagi_linux_write(fd, b, sent); }
lean_obj_res tsunagi_linux_random(uint32_t size) {
  lean_object *b = lean_alloc_sarray(1, 0, size);
  return bytes(getrandom(lean_sarray_cptr(b), size, 0), b);
}
// A new view of what is open as 0, so that O_NONBLOCK does not change it for others.
lean_obj_res tsunagi_linux_open_input(void) { return number(open("/proc/self/fd/0", O_RDONLY | O_NOCTTY | O_NONBLOCK | O_CLOEXEC)); }

static lean_obj_res opened(b_lean_obj_arg name, uint64_t flags, uint64_t mode, uint8_t anywhere) {
  struct open_how how = {.flags = flags | O_CLOEXEC, .mode = mode,
                         .resolve = RESOLVE_NO_MAGICLINKS | (anywhere ? 0 : RESOLVE_BENEATH)};
  return number(syscall(SYS_openat2, AT_FDCWD, lean_sarray_cptr(name), &how, sizeof how));
}
lean_obj_res tsunagi_linux_open_dir(b_lean_obj_arg name, uint8_t anywhere) {
  return opened(name, O_RDONLY | O_DIRECTORY, 0, anywhere);
}
lean_obj_res tsunagi_linux_open_data(b_lean_obj_arg name, uint8_t anywhere) {
  return opened(name, O_RDWR | O_CREAT | O_NOFOLLOW | O_NONBLOCK | O_NOCTTY, anywhere ? 0666 : 0600, anywhere);
}
lean_obj_res tsunagi_linux_set_mode(uint32_t fd, uint32_t mode) { return number(fchmod(fd, mode & 07777)); }
lean_obj_res tsunagi_linux_list(uint32_t dir) {
  lean_object *b = lean_alloc_sarray(1, 0, 32768);
  return bytes(syscall(SYS_getdents64, dir, lean_sarray_cptr(b), 32768), b);
}
static const char *text(b_lean_obj_arg b) { return (const char *)lean_sarray_cptr(b); }
lean_obj_res tsunagi_linux_create_in(uint32_t dir, b_lean_obj_arg name, uint32_t mode) {
  return number(openat(dir, text(name), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, mode & 0777));
}
lean_obj_res tsunagi_linux_make_dir(uint32_t dir, b_lean_obj_arg name) { return number(mkdirat(dir, text(name), 0700)); }
lean_obj_res tsunagi_linux_remove(uint32_t dir, b_lean_obj_arg name, uint8_t directory) {
  return number(unlinkat(dir, text(name), directory ? AT_REMOVEDIR : 0));
}
static lean_obj_res pair(lean_obj_arg a, lean_obj_arg b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}
// Type, permissions, size, and when it was changed.
lean_obj_res tsunagi_linux_info(uint32_t dir, b_lean_obj_arg name) {
  struct stat s;
  if (fstatat(dir, text(name), &s, AT_SYMLINK_NOFOLLOW) < 0) return failed();
  return wrap(1, pair(lean_box_uint32(s.st_mode & S_IFMT), pair(lean_box_uint32(s.st_mode & 07777),
    pair(lean_uint64_to_nat(s.st_size), lean_uint64_to_nat(s.st_mtim.tv_sec < 0 ? 0 : s.st_mtim.tv_sec)))));
}
lean_obj_res tsunagi_linux_runnable(b_lean_obj_arg name) {
  struct stat s;
  if (faccessat(AT_FDCWD, text(name), X_OK, AT_EACCESS) < 0 || stat(text(name), &s) < 0) return failed();
  return number(S_ISREG(s.st_mode));
}
lean_obj_res tsunagi_linux_move(uint32_t dir, b_lean_obj_arg name, uint32_t to, b_lean_obj_arg new, uint8_t replace) {
  return number(syscall(SYS_renameat2, dir, text(name), to, text(new), replace ? 0 : 1 /* RENAME_NOREPLACE */));
}
lean_obj_res tsunagi_linux_read_at(uint32_t fd, uint32_t most, uint64_t offset) {
  lean_object *b = lean_alloc_sarray(1, 0, most);
  return bytes(pread(fd, lean_sarray_cptr(b), most, offset), b);
}
lean_obj_res tsunagi_linux_write_at(uint32_t fd, b_lean_obj_arg b, uint64_t written, uint64_t offset) {
  size_t size = lean_sarray_size(b);
  size_t left = written < size ? size - written : 0;
  return number(pwrite(fd, lean_sarray_cptr(b) + (size - left), left < 1u << 30 ? left : 1u << 30, offset));
}
lean_obj_res tsunagi_linux_resize(uint32_t fd, uint64_t size) { return number(ftruncate(fd, size)); }
lean_obj_res tsunagi_linux_lock(uint32_t fd) { return number(flock(fd, LOCK_EX | LOCK_NB)); }

lean_obj_res tsunagi_linux_pipe(void) {
  int p[2];
  if (pipe2(p, O_CLOEXEC) < 0) return failed();
  return wrap(1, pair(lean_box_uint32(p[0]), lean_box_uint32(p[1])));
}
extern char **environ;
// The signals that a program gets if a thread starts it: a thread has none itself.
static __thread const sigset_t *mine;
// That no program may get more rights than we have belongs to a thread too. Whoever starts one looks here, and each thread before its next job.
static int strict;
// Starts a program: clone, and in the new process dup2 and execve. If that does not work, the new process tells the
// error through a pipe, which closes by itself if it works. It is not clone3: Docker and Kubernetes answer that with
// ENOSYS, since their filters cannot look into its arguments.
lean_obj_res tsunagi_linux_spawn(b_lean_obj_arg program, b_lean_obj_arg arguments, b_lean_obj_arg variables, uint8_t own,
                                 uint32_t input, uint32_t output, uint32_t errors) {
  size_t n = lean_array_size(arguments), m = lean_array_size(variables);
  char **argv = malloc((n + 2 + m + 1) * sizeof *argv), **envp = argv + n + 2;
  int tell[2], error = 0, child = -1;
  if (!argv) lean_internal_panic_out_of_memory();
  argv[0] = (char *)text(program);
  for (size_t i = 0; i < n; i++) argv[i + 1] = (char *)text(lean_array_get_core(arguments, i));
  argv[n + 1] = NULL;
  for (size_t i = 0; i < m; i++) envp[i] = (char *)text(lean_array_get_core(variables, i));
  envp[m] = NULL;
  if (pipe2(tell, O_CLOEXEC) < 0) {
    free(argv);
    return failed();
  }
  // No signal may come between: our handler would run in the new process.
  sigset_t all, before;
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &before);
  long pid = syscall(SYS_clone, CLONE_PIDFD | SIGCHLD, NULL, &child, NULL, 0);
  if (pid == 0) {
    for (int s = 1; s < 32; s++) signal(s, SIG_DFL);
    // If a number is already the right one, dup2 would leave it to be closed.
    int in = fcntl(input, F_DUPFD, 3), out = fcntl(output, F_DUPFD, 3);
    int err = errors == UINT32_MAX ? 2 : fcntl(errors, F_DUPFD, 3);
    if (in >= 0 && out >= 0 && err >= 0 && dup2(in, 0) >= 0 && dup2(out, 1) >= 0 && (err == 2 || dup2(err, 2) >= 0)) {
      close(in);
      close(out);
      if (err != 2) close(err);
      pthread_sigmask(SIG_SETMASK, mine ? mine : &before, NULL);
      if (!__atomic_load_n(&strict, __ATOMIC_ACQUIRE) || prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0) execve(argv[0], argv, own ? environ : envp);
    }
    error = errno;
    if (write(tell[1], &error, sizeof error) < 0) _exit(126);
    _exit(127);
  }
  if (pid < 0) error = errno;
  pthread_sigmask(SIG_SETMASK, &before, NULL);
  free(argv);
  close(tell[1]);
  if (pid > 0) {
    ssize_t got;
    while ((got = read(tell[0], &error, sizeof error)) < 0 && errno == EINTR) {}
    if (got == 0) error = 0;
    if (error) {
      siginfo_t info;
      while (waitid(P_PIDFD, child, &info, WEXITED) < 0 && errno == EINTR) {}
      close(child);
    }
  }
  close(tell[0]);
  errno = error;
  return error ? failed() : number(child);
}
lean_obj_res tsunagi_linux_outcome(uint32_t child) {
  siginfo_t info = {0};
  if (waitid(P_PIDFD, child, &info, WEXITED | WNOHANG) < 0) return failed();
  if (info.si_pid == 0) return number(1000000);
  return number(info.si_code == CLD_EXITED ? info.si_status : 256 + info.si_status);
}
lean_obj_res tsunagi_linux_signal(uint32_t child, uint32_t number_) {
  return number(syscall(SYS_pidfd_send_signal, child, number_, NULL, 0));
}

// Lean has more threads than one, and a signal can come to any of them. So signalfd is of no use here: a handler
// writes to a pipe. It is never closed, so its number never belongs to anybody else.
static int hook = -1;
// Any thread may ask for signals, or change the terminal. They do so one after the other.
static pthread_mutex_t process = PTHREAD_MUTEX_INITIALIZER;
// How the terminal was. Also when the program ends in another way than it should, this puts it right; only after
// SIGKILL nobody can.
static struct termios normal;
static volatile sig_atomic_t raw = -1;
static void put_right(void) {
  if (raw >= 0) tcsetattr(raw, TCSANOW, &normal);
}
static void heard(int s) {
  int before = errno;
  char c = s;
  if (write(hook, &c, 1) < 0 && errno != EAGAIN) { // nobody reads any more, or nobody ever did
    put_right();
    signal(s, SIG_DFL);
    raise(s);
  }
  errno = before;
}
static void hear(void) {
  struct sigaction a = {.sa_handler = heard, .sa_flags = SA_RESTART};
  sigemptyset(&a.sa_mask);
  sigaction(SIGINT, &a, NULL);
  sigaction(SIGTERM, &a, NULL);
  sigaction(SIGHUP, &a, NULL);
}
lean_obj_res tsunagi_linux_signals(void) {
  int p[2];
  if (pipe2(p, O_CLOEXEC | O_NONBLOCK) < 0) return failed();
  pthread_mutex_lock(&process);
  if (hook < 0) {
    hook = p[1];
  } else {
    dup3(p[1], hook, O_CLOEXEC);
    close(p[1]);
  }
  hear();
  pthread_mutex_unlock(&process);
  return number(p[0]);
}

static lean_obj_res from(const address *a) {
  uint64_t halves[2] = {0, 0};
  uint32_t zone = 0, port = 0;
  if (a->any.sa_family == AF_INET6) {
    memcpy(halves, &a->six.sin6_addr, 16);
    halves[0] = be64toh(halves[0]), halves[1] = be64toh(halves[1]);
    zone = a->six.sin6_scope_id, port = ntohs(a->six.sin6_port);
  } else if (a->any.sa_family == AF_INET) {
    halves[1] = ntohl(a->four.sin_addr.s_addr), port = ntohs(a->four.sin_port);
  }
  return pair(lean_box(a->any.sa_family == AF_INET6),
              pair(lean_box_uint64(halves[0]), pair(lean_box_uint64(halves[1]), pair(lean_box_uint32(zone), lean_box_uint32(port)))));
}
// Inside of this computer the address is a name, which can be longer than ours. Only its kind is looked at then.
lean_obj_res tsunagi_linux_peer_address(uint32_t fd) {
  address a = {.size = sizeof a.six};
  return getpeername(fd, &a.any, &a.size) < 0 ? failed() : wrap(1, from(&a));
}
lean_obj_res tsunagi_linux_peer_user(uint32_t fd) {
  struct ucred who = {0};
  socklen_t n = sizeof who;
  return getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &who, &n) < 0 ? failed() : wrap(1, lean_box_uint32(who.uid));
}
lean_obj_res tsunagi_linux_udp(uint8_t six) { return ip_socket(SOCK_DGRAM | SOCK_NONBLOCK, six); }
lean_obj_res tsunagi_linux_send_to(uint32_t fd, uint8_t six, uint64_t high, uint64_t low, uint32_t zone, uint16_t port, b_lean_obj_arg b) {
  address a = to(six, high, low, zone, port);
  return number(sendto(fd, lean_sarray_cptr(b), lean_sarray_size(b), MSG_NOSIGNAL, &a.any, a.size));
}
lean_obj_res tsunagi_linux_receive_from(uint32_t fd, uint32_t most) {
  address a = {.size = sizeof a.six};
  lean_object *b = lean_alloc_sarray(1, 0, most);
  ssize_t n = recvfrom(fd, lean_sarray_cptr(b), most, 0, &a.any, &a.size);
  if (n < 0) return bytes(n, b);
  lean_sarray_set_size(b, n);
  return wrap(1, pair(b, from(&a)));
}
lean_obj_res tsunagi_linux_local_socket(void) { return number(socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0)); }
static struct sockaddr_un local(b_lean_obj_arg name) {
  struct sockaddr_un a = {.sun_family = AF_UNIX};
  size_t n = lean_sarray_size(name);
  memcpy(a.sun_path, lean_sarray_cptr(name), n < sizeof a.sun_path ? n : sizeof a.sun_path);
  return a;
}
lean_obj_res tsunagi_linux_bind_local(uint32_t fd, b_lean_obj_arg name) {
  struct sockaddr_un a = local(name);
  return number(bind(fd, (struct sockaddr *)&a, sizeof a));
}
lean_obj_res tsunagi_linux_connect_local(uint32_t fd, b_lean_obj_arg name) {
  struct sockaddr_un a = local(name);
  return number(connect(fd, (struct sockaddr *)&a, sizeof a));
}

lean_obj_res tsunagi_linux_open_terminal(void) { return number(open("/dev/tty", O_RDWR | O_NOCTTY | O_NONBLOCK | O_CLOEXEC)); }
lean_obj_res tsunagi_linux_window_size(uint32_t fd) {
  struct winsize w;
  if (ioctl(fd, TIOCGWINSZ, &w) < 0) return failed();
  return wrap(1, pair(lean_box_uint32(w.ws_row), lean_box_uint32(w.ws_col)));
}
static int raw_on(uint32_t fd) {
  static int once = 0;
  if (raw < 0 && tcgetattr(fd, &normal) < 0) return -1;
  struct termios t = normal;
  t.c_lflag &= ~(ICANON | ECHO);
  t.c_cc[VMIN] = 1;
  t.c_cc[VTIME] = 0;
  if (!once) atexit(put_right);
  once = 1;
  hear();
  raw = fd;
  if (tcsetattr(fd, TCSANOW, &t) < 0) {
    raw = -1;
    return -1;
  }
  return 0;
}
lean_obj_res tsunagi_linux_raw_on(uint32_t fd) {
  pthread_mutex_lock(&process);
  int r = raw_on(fd);
  pthread_mutex_unlock(&process);
  return number(r);
}
lean_obj_res tsunagi_linux_raw_off(uint32_t fd) {
  pthread_mutex_lock(&process);
  int r = tcsetattr(fd, TCSANOW, &normal);
  raw = -1;
  pthread_mutex_unlock(&process);
  return number(r);
}

// Lean runs the program in another thread than the first one, and a name belongs to a thread. `ps` shows that of the first.
lean_obj_res tsunagi_linux_process_name(b_lean_obj_arg name) {
  int fd = open("/proc/self/comm", O_WRONLY | O_CLOEXEC);
  if (fd >= 0) {
    if (write(fd, text(name), strlen(text(name))) < 0) {} // then only our own thread has it
    close(fd);
  }
  return number(prctl(PR_SET_NAME, text(name), 0, 0, 0));
}
lean_obj_res tsunagi_linux_no_new_privileges(void) {
  __atomic_store_n(&strict, 1, __ATOMIC_RELEASE);
  return number(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0));
}
lean_obj_res tsunagi_linux_not_dumpable(void) { return number(prctl(PR_SET_DUMPABLE, 0, 0, 0, 0)); }
// Only lower: what may be raised again later stays as it is.
lean_obj_res tsunagi_linux_set_limit(uint32_t what, uint64_t value) {
  struct rlimit l;
  if (getrlimit(what, &l) < 0) return failed();
  l.rlim_cur = value > INT64_MAX ? INT64_MAX : value; // for files Linux would take more than that for a negative number
  if (what == RLIMIT_FSIZE) signal(SIGXFSZ, SIG_IGN); // so a write that is too long fails, and does not end us
  return number(setrlimit(what, &l));
}
// All that this Linux knows is forbidden for files, and then allowed again below the directory where we run, but for
// starting programs. It is for all threads. Linux before 7.0 can do that only for one,
// and then we say no: who asks for this must not get less.
#ifndef LANDLOCK_RESTRICT_SELF_TSYNC
#define LANDLOCK_RESTRICT_SELF_TSYNC (1U << 3)
#endif
// Files below the directory where the program runs, and `/etc/resolv.conf` and `/etc/hosts`: without them it would find no names any more.
// And `/proc/self/statm`, which says how much memory the program has. Linux makes that file anew when it has forgotten it, and a rule is only for the
// one that was there. So it stays open to the end, but only as a place (`O_PATH`): nobody can read or write with that, and Linux does not forget it, nor
// the directory that it is in. The names in that one can be read, and with them how many things we have open, but no other file there.
lean_obj_res tsunagi_linux_confine(void) {
  int version = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
  if (version >= 0 && version < 8) version = -1, errno = EOPNOTSUPP;
  if (version < 0) return failed();
  uint64_t all = (1ull << 16) - 1;
  struct landlock_ruleset_attr rules = {.handled_access_fs = all};
  int fd = syscall(SYS_landlock_create_ruleset, &rules, sizeof rules.handled_access_fs, 0);
  if (fd < 0) return failed();
  struct landlock_path_beneath_attr here = {.allowed_access = all & ~(uint64_t)LANDLOCK_ACCESS_FS_EXECUTE,
                                            .parent_fd = open(".", O_PATH | O_DIRECTORY | O_CLOEXEC)};
  int bad = here.parent_fd < 0 || syscall(SYS_landlock_add_rule, fd, LANDLOCK_RULE_PATH_BENEATH, &here, 0) < 0;
  // They need not be there. If somebody puts a new file in the place of one later, that one is closed to us.
  const char *names[] = {"/etc/resolv.conf", "/etc/hosts", "/proc/self", "/proc/self/statm"};
  static int kept = -1;
  for (int i = 0; i < 4 && !bad; i++) {
    struct landlock_path_beneath_attr name = {.allowed_access = i == 2 ? LANDLOCK_ACCESS_FS_READ_DIR : LANDLOCK_ACCESS_FS_READ_FILE, .parent_fd = open(names[i], O_PATH | O_CLOEXEC)};
    if (name.parent_fd < 0) continue;
    bad = syscall(SYS_landlock_add_rule, fd, LANDLOCK_RULE_PATH_BENEATH, &name, 0) < 0;
    int error = errno;
    if (i == 3 && kept < 0 && !bad) kept = name.parent_fd; else close(name.parent_fd);
    errno = error;
  }
  bad = bad || prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) < 0 || syscall(SYS_landlock_restrict_self, fd, LANDLOCK_RESTRICT_SELF_TSYNC) < 0;
  int error = errno;
  if (here.parent_fd >= 0) close(here.parent_fd);
  close(fd);
  errno = error;
  return number(bad ? -1 : 0);
}
lean_obj_res tsunagi_linux_system(void) {
  struct sysinfo s;
  if (sysinfo(&s) < 0) return failed();
  return wrap(1, pair(lean_uint64_to_nat((uint64_t)s.totalram * s.mem_unit), pair(lean_uint64_to_nat((uint64_t)s.freeram * s.mem_unit),
    pair(lean_uint64_to_nat(s.loads[0] * 100 >> SI_LOAD_SHIFT), lean_uint64_to_nat(s.uptime)))));
}
lean_obj_res tsunagi_linux_usage(void) {
  struct rusage u;
  if (getrusage(RUSAGE_SELF, &u) < 0) return failed();
  uint64_t ms = (u.ru_utime.tv_sec + u.ru_stime.tv_sec) * 1000 + (u.ru_utime.tv_usec + u.ru_stime.tv_usec) / 1000;
  return wrap(1, pair(lean_uint64_to_nat(ms), lean_uint64_to_nat((uint64_t)u.ru_maxrss * 1024)));
}
lean_obj_res tsunagi_linux_space(uint32_t dir) {
  struct statvfs s;
  if (fstatvfs(dir, &s) < 0) return failed();
  return wrap(1, pair(lean_uint64_to_nat((uint64_t)s.f_bavail * s.f_frsize), lean_uint64_to_nat((uint64_t)s.f_blocks * s.f_frsize)));
}
lean_obj_res tsunagi_linux_notices(void) { return number(inotify_init1(IN_NONBLOCK | IN_CLOEXEC)); }
lean_obj_res tsunagi_linux_watch_dir(uint32_t fd, uint32_t dir) {
  char name[40];
  snprintf(name, sizeof name, "/proc/self/fd/%u", dir);
  return number(inotify_add_watch(fd, name, IN_CREATE | IN_CLOSE_WRITE | IN_DELETE | IN_MOVED_FROM | IN_MOVED_TO));
}

// Another runtime has threads of its own, and takes only the calls above (`own/lean/lean.h`).
#ifndef TSUNAGI_CALLS_ONLY

// Threads. Jobs and letters are Lean values that nobody changes. `lean_mark_mt` makes Lean count with atomic instructions who uses
// them, from before the moment at which another thread can see them.
void lean_initialize_thread(void);
void lean_finalize_thread(void);
struct line { // the first that came goes first
  lean_object *first, *last; // cons cells of Lean, where nobody else sees them yet
};
// A program with one thread has an event loop of its own, and this is how it hears of letters and of what is shared. All of this is only touched with the lock of the crew.
struct alone {
  int bell;
  bool rung; // and nobody has looked yet
  uint32_t *news;
  size_t many, room;
};
// A task that rests until the first of some things happens. Whoever sees that makes a job of it (`wake_`), and all else that it waited for is called off.
struct rest {
  lean_object *what;    // NULL: this place is free
  uint32_t place, age;  // `age` grows each time, so what epoll says late is about nobody
  uint32_t free;        // the next free place, and 1 more
  uint32_t box;         // an inbox, or 0
  uint64_t until;
  size_t heap;          // where it is among those with a deadline, and 1 more, or 0
  struct common *common;
  uint64_t uses;
  struct rest *before, *after; // these three are touched with the lock of the waiting ones of `common`
  bool linked;
};
struct box {
  uint32_t most, first, count, age; // `age` grows when it is closed, so an address of the one before does not fit
  bool open, sealed;
  lean_object **all;    // a ring with room for `most`
  struct rest *rest;    // who goes on when there is a letter
  bool waits;           // or the bell rings then
};
struct crew {
  pthread_mutex_t lock;
  struct line jobs;
  struct alone alone;
  struct box *boxes; // the number of one is its place, and the highest bit
  uint32_t used, room, *closed, closings;
  // All threads sleep in this epoll, and it knows all that the resting tasks wait for. What it has told once it forgets, and it wakes one thread for one event.
  int epoll, call, timer;
  uint32_t idle, turns; // how many threads sleep there
  bool called;
  struct rest **rests, **heap;
  uint32_t places, free;
  size_t room_, late, lates;
};
#define BOX 0x80000000u
#define CALL UINT64_MAX // for epoll, in place of a resting task
#define TIMER (UINT64_MAX - 1)
static struct crew *crew(b_lean_obj_arg o) { return lean_get_external_data(o); }
static void add(struct line *l, lean_obj_arg what) {
  lean_object *cell = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(cell, 0, what);
  lean_ctor_set(cell, 1, lean_box(0));
  lean_mark_mt(cell); // it is made here, and taken by another thread
  if (l->first) lean_ctor_set(l->last, 1, cell);
  else l->first = cell;
  l->last = cell;
}
static void nothing(void *p) { (void)p; } // the threads have it as long as the program runs
static void none(void *p, b_lean_obj_arg f) { (void)p, (void)f; }
static lean_external_class *crews;
static void crews_once(void) { crews = lean_register_external_class(nothing, none); }
static void *more(void *p, size_t bytes) {
  if (!(p = realloc(p, bytes))) lean_internal_panic_out_of_memory();
  return p;
}
static struct alone *whose(struct crew *c, uint32_t bell) {
  if ((uint32_t)c->alone.bell != bell) lean_internal_panic("Tsunagi: a bell that belongs to nobody");
  return &c->alone;
}
static void ring(struct alone *t) {
  uint64_t one = 1;
  if (t->rung) return;
  t->rung = true;
  while (write(t->bell, &one, sizeof one) < 0 && errno == EINTR) {}
}
static void quiet(struct alone *t) {
  uint64_t times;
  if (!t->rung) return;
  while (read(t->bell, &times, sizeof times) < 0 && errno == EINTR) {}
  t->rung = false;
}
// If there is a job and a thread that sleeps, one wakes. It calls the next one if there is more, so one call at a time is enough.
static void call(struct crew *c) {
  uint64_t one = 1;
  if (!c->jobs.first || !c->idle || c->called) return;
  c->called = true;
  while (write(c->call, &one, sizeof one) < 0 && errno == EINTR) {}
}
enum { READY, LATE, TOLD, FAILED }; // why it goes on. With FAILED the error number is added
// Who puts something in from outside has to `call`.
static void job(struct crew *c, lean_obj_arg what, uint32_t why) {
  add(&c->jobs, pair(what, lean_box_uint32(why)));
}
static void none_left(struct crew *c) {
  int e = errno;
  if (c->epoll >= 0) close(c->epoll);
  if (c->call >= 0) close(c->call);
  if (c->timer >= 0) close(c->timer);
  free(c);
  errno = e;
}
lean_obj_res tsunagi_linux_crew(void) {
  static pthread_once_t once = PTHREAD_ONCE_INIT;
  pthread_once(&once, crews_once);
  struct crew *c = calloc(1, sizeof *c);
  if (!c) lean_internal_panic_out_of_memory();
  c->call = c->timer = c->alone.bell = -1;
  // These two are never read. Each new write, and each time that is over, is a new event.
  struct epoll_event calls = {.events = EPOLLIN | EPOLLET, .data.u64 = CALL}, times = {.events = EPOLLIN | EPOLLET, .data.u64 = TIMER};
  if ((c->epoll = epoll_create1(EPOLL_CLOEXEC)) < 0 || (c->call = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK)) < 0 ||
      (c->timer = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK)) < 0 ||
      epoll_ctl(c->epoll, EPOLL_CTL_ADD, c->call, &calls) < 0 || epoll_ctl(c->epoll, EPOLL_CTL_ADD, c->timer, &times) < 0) {
    none_left(c);
    return failed();
  }
  pthread_mutex_init(&c->lock, NULL);
  return wrap(1, lean_alloc_external(crews, c));
}
lean_obj_res tsunagi_linux_bell(b_lean_obj_arg o) {
  struct crew *c = crew(o);
  int bell = -1;
  pthread_mutex_lock(&c->lock);
  if (c->alone.bell >= 0) errno = EBUSY;
  else bell = c->alone.bell = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
  pthread_mutex_unlock(&c->lock);
  return number(bell);
}
static sigset_t first_mask;
static void *work(void *f) {
  mine = &first_mask;
  lean_initialize_thread();
  lean_dec(lean_apply_1(f, lean_box(0)));
  lean_finalize_thread();
  return NULL;
}
lean_obj_res tsunagi_linux_thread(lean_obj_arg f) {
  pthread_t t;
  pthread_attr_t how;
  sigset_t all, before;
  lean_mark_mt(f);
  pthread_attr_init(&how);
  pthread_attr_setdetachstate(&how, PTHREAD_CREATE_DETACHED);
  pthread_attr_setstacksize(&how, 1ul << 30); // as much as the one of `main`, so that it does not matter where something runs. Only what is used of it takes memory
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &before);
  if (!mine) first_mask = before;
  int e = pthread_create(&t, &how, work, f);
  pthread_sigmask(SIG_SETMASK, &before, NULL);
  pthread_attr_destroy(&how);
  if (e) lean_dec(f);
  errno = e;
  return number(e ? -1 : 0);
}
lean_obj_res tsunagi_linux_hand(b_lean_obj_arg o, lean_obj_arg what) {
  struct crew *c = crew(o);
  pthread_mutex_lock(&c->lock);
  job(c, what, TOLD);
  call(c);
  pthread_mutex_unlock(&c->lock);
  return number(0);
}
static lean_obj_res option(lean_object *what) { return wrap(1, what ? wrap(1, what) : lean_box(0)); }

// What is shared. Lean changes a value in its place only if just one has it, and never one that was marked for more threads. So what lies here is not marked:
// whoever has the lock is the only one that touches it. What goes in and what comes out is marked, with all below it, since others have that too.
// For each of 64 bits it knows when a part with that bit was last changed. Who waits says which bits it is about, and when it has looked. So a change between
// the look and the wait is not missed.
struct common {
  pthread_mutex_t lock;
  lean_object *value;
  // This lock is for what follows. It is only held for a moment, also by who has the lock of the crew, and never while `f` calculates.
  pthread_mutex_t waiting;
  uint64_t stamp, changed[64];
  struct rest *first, *last; // the resting ones. The first that came goes on first
  struct crew *crew; // who is alone has looked, and the bell is to ring if one of `uses` changes
  uint64_t uses;
};
static void mark(lean_object *o) {
  if (lean_is_scalar(o)) return;
  lean_mark_mt(o);
}
lean_obj_res tsunagi_linux_common(lean_obj_arg first) {
  static pthread_once_t once = PTHREAD_ONCE_INIT;
  pthread_once(&once, crews_once);
  struct common *c = calloc(1, sizeof *c);
  if (!c) lean_internal_panic_out_of_memory();
  pthread_mutex_init(&c->lock, NULL);
  pthread_mutex_init(&c->waiting, NULL);
  mark(first);
  c->value = first;
  return wrap(1, lean_alloc_external(crews, c));
}
static void tell(struct alone *t, uint32_t what) {
  if (t->many == t->room) t->news = more(t->news, (t->room = t->room ? 2 * t->room : 16) * sizeof *t->news);
  t->news[t->many++] = what;
  ring(t);
}
static void unlink_(struct common *c, struct rest *r) {
  if (!r->linked) return;
  if (r->before) r->before->after = r->after; else c->first = r->after;
  if (r->after) r->after->before = r->before; else c->last = r->before;
  r->linked = false;
}
// Those with a deadline are a heap: none is earlier than the one at half its place.
static void put(struct crew *c, size_t i, struct rest *r) { c->heap[i - 1] = r, r->heap = i; }
static void settle(struct crew *c, size_t i, struct rest *r) {
  for (; i > 1 && c->heap[i / 2 - 1]->until > r->until; i /= 2) put(c, i, c->heap[i / 2 - 1]);
  for (size_t k; (k = 2 * i) <= c->late; i = k) {
    if (k < c->late && c->heap[k]->until < c->heap[k - 1]->until) k++;
    if (c->heap[k - 1]->until >= r->until) break;
    put(c, i, c->heap[k - 1]);
  }
  put(c, i, r);
}
static uint64_t now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}
static void set_timer(struct crew *c) {
  if (!c->late) return;
  // More than the clock will ever say is no time for Linux.
  uint64_t t = c->heap[0]->until < (1ull << 50) ? c->heap[0]->until : 1ull << 50;
  struct itimerspec at = {.it_value = {.tv_sec = t / 1000, .tv_nsec = t % 1000 * 1000000 + !t}};
  timerfd_settime(c->timer, TFD_TIMER_ABSTIME, &at, NULL);
}
// It goes on. All of this is done with the lock of the crew.
static void wake_(struct crew *c, struct rest *r, uint32_t why) {
  if (r->common) {
    pthread_mutex_lock(&r->common->waiting);
    unlink_(r->common, r);
    pthread_mutex_unlock(&r->common->waiting);
  }
  if (r->box) c->boxes[r->box & ~BOX].rest = NULL;
  if (r->heap) {
    size_t i = r->heap;
    struct rest *last = c->heap[--c->late];
    r->heap = 0;
    if (last != r) settle(c, i, last);
  }
  lean_object *what = r->what;
  r->what = NULL;
  r->age++;
  r->free = c->free;
  c->free = r->place + 1;
  job(c, what, why);
}
static void wake_at(struct crew *c, uint64_t id, uint32_t why) {
  struct rest *r = c->rests[(uint32_t)id];
  if (r->what && r->age == id >> 32) wake_(c, r, why);
}
static uint64_t id(struct rest *r) { return (uint64_t)r->age << 32 | r->place; }
static struct rest *place(struct crew *c) {
  if (c->free) {
    struct rest *r = c->rests[c->free - 1];
    c->free = r->free;
    return r;
  }
  // The highest places are `CALL` and `TIMER`.
  if (c->places >= UINT32_MAX / 2) lean_internal_panic_out_of_memory();
  if (c->places == c->room_) c->rests = more(c->rests, (c->room_ = c->room_ ? 2 * c->room_ : 16) * sizeof *c->rests);
  struct rest *r = more(NULL, sizeof *r);
  *r = (struct rest){.place = c->places};
  return c->rests[c->places++] = r;
}
// What it gives is marked, and nobody has the lock any more. `early`: `f` may say that it is too early.
static lean_object *change(struct common *c, uint64_t writes, lean_obj_arg f, bool early, uint64_t *seen) {
  mark(f);
  pthread_mutex_lock(&c->lock);
  lean_object *both = lean_apply_1(f, c->value), *out = lean_ctor_get(both, 0);
  c->value = lean_ctor_get(both, 1);
  lean_inc(out);
  lean_inc(c->value);
  lean_dec(both);
  mark(out);
  struct crew *w = NULL, *bell = NULL;
  uint64_t few[16], *woken = few;
  size_t many = 0, room = sizeof few / sizeof *few;
  pthread_mutex_lock(&c->waiting);
  if (writes && !(early && lean_is_scalar(out))) {
    c->stamp++;
    for (uint64_t b = writes; b; b &= b - 1) c->changed[__builtin_ctzll(b)] = c->stamp;
    for (struct rest *r = c->first, *after; r; r = after) {
      after = r->after;
      if (!(r->uses & writes)) continue;
      unlink_(c, r);
      if (many == room) {
        uint64_t *old = woken;
        woken = more(old == few ? NULL : old, (room *= 2) * sizeof *woken);
        if (old == few) memcpy(woken, few, sizeof few);
      }
      woken[many++] = id(r);
    }
    w = c->crew;
    if (c->uses & writes) bell = w, c->uses = 0;
  }
  if (seen) *seen = c->stamp;
  pthread_mutex_unlock(&c->waiting);
  pthread_mutex_unlock(&c->lock);
  if (many || bell) {
    pthread_mutex_lock(&w->lock);
    if (bell) tell(&w->alone, 0);
    // Some may have gone on for another reason meanwhile.
    for (size_t i = 0; i < many; i++) wake_at(w, woken[i], TOLD);
    call(w);
    pthread_mutex_unlock(&w->lock);
  }
  if (woken != few) free(woken);
  return out;
}
static bool changed(struct common *c, uint64_t uses, uint64_t seen) {
  for (; uses; uses &= uses - 1) if (c->changed[__builtin_ctzll(uses)] > seen) return true;
  return false;
}
lean_obj_res tsunagi_linux_update(b_lean_obj_arg o, uint64_t writes, lean_obj_arg f) {
  return wrap(1, change(lean_get_external_data(o), writes, f, false, NULL));
}
lean_obj_res tsunagi_linux_attempt(b_lean_obj_arg o, uint64_t writes, lean_obj_arg f) {
  uint64_t seen;
  lean_object *out = change(lean_get_external_data(o), writes, f, true, &seen);
  return wrap(1, pair(out, lean_box_uint64(seen)));
}
lean_obj_res tsunagi_linux_watch(b_lean_obj_arg o, b_lean_obj_arg p, uint64_t uses, uint64_t seen, uint32_t bell) {
  struct crew *w = crew(o);
  struct common *c = lean_get_external_data(p);
  whose(w, bell);
  pthread_mutex_lock(&c->waiting);
  bool there = changed(c, uses, seen);
  if (!there) c->crew = w, c->uses |= uses;
  pthread_mutex_unlock(&c->waiting);
  return wrap(1, lean_box(there));
}

// What is sent.
static struct box *box(struct crew *c, uint32_t n) {
  n &= ~BOX;
  if (n >= c->used || !c->boxes[n].open) lean_internal_panic("Tsunagi: an inbox that is not open");
  return &c->boxes[n];
}
lean_obj_res tsunagi_linux_open_box(b_lean_obj_arg o, uint32_t most) {
  struct crew *c = crew(o);
  lean_object **all = more(NULL, (most ? most : 1) * sizeof *all);
  pthread_mutex_lock(&c->lock);
  uint32_t n;
  if (c->closings) n = c->closed[--c->closings];
  else {
    if (c->used == c->room) {
      if (c->room >= BOX / 2) lean_internal_panic_out_of_memory();
      c->room = c->room ? 2 * c->room : 16;
      c->boxes = more(c->boxes, c->room * sizeof *c->boxes);
      c->closed = more(c->closed, c->room * sizeof *c->closed);
    }
    n = c->used++;
    c->boxes[n].age = 0;
  }
  uint32_t age = c->boxes[n].age;
  c->boxes[n] = (struct box){.most = most, .age = age, .open = true, .all = all};
  pthread_mutex_unlock(&c->lock);
  return wrap(1, pair(lean_box_uint32(BOX | n), lean_uint64_to_nat((uint64_t)age << 32 | n)));
}
// Who sends finds no such inbox any more. Who has it can still close it.
lean_obj_res tsunagi_linux_end_box(b_lean_obj_arg o, uint32_t n) {
  struct crew *c = crew(o);
  lean_object *all = lean_box(0);
  pthread_mutex_lock(&c->lock);
  struct box *b = box(c, n), was = *b;
  b->sealed = true;
  b->count = 0;
  pthread_mutex_unlock(&c->lock);
  // Nobody puts anything there any more, and only who has it takes something out.
  while (was.count--) {
    lean_object *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, was.all[((uint64_t)was.first + was.count) % was.most]);
    lean_ctor_set(cell, 1, all);
    all = cell;
  }
  return wrap(1, all);
}
lean_obj_res tsunagi_linux_close_box(b_lean_obj_arg o, uint32_t n) {
  struct crew *c = crew(o);
  pthread_mutex_lock(&c->lock);
  struct box *b = box(c, n), was = *b;
  b->open = false;
  b->all = NULL;
  if (++b->age) c->closed[c->closings++] = n & ~BOX; // else all addresses of this place were used
  pthread_mutex_unlock(&c->lock);
  for (uint32_t i = 0; i < was.count; i++) lean_dec(was.all[(was.first + i) % was.most]);
  free(was.all);
  return number(0);
}
lean_obj_res tsunagi_linux_post(b_lean_obj_arg o, b_lean_obj_arg to, lean_obj_arg what) {
  struct crew *c = crew(o);
  int answer = 2;
  lean_mark_mt(what); // another thread may take it
  uint64_t at = lean_uint64_of_nat(to);
  uint32_t n = at, age = at >> 32;
  pthread_mutex_lock(&c->lock);
  if (n < c->used && c->boxes[n].open && !c->boxes[n].sealed && c->boxes[n].age == age) {
    struct box *b = &c->boxes[n];
    if (b->count >= b->most) answer = 1;
    else {
      answer = 0;
      b->all[((uint64_t)b->first + b->count++) % b->most] = what;
      if (b->rest) {
        wake_(c, b->rest, TOLD);
        call(c);
      } else if (b->waits) {
        b->waits = false;
        tell(&c->alone, BOX | n);
      }
    }
  }
  pthread_mutex_unlock(&c->lock);
  if (answer) lean_dec(what);
  return number(answer);
}
lean_obj_res tsunagi_linux_poll(b_lean_obj_arg o, uint32_t n) {
  struct crew *c = crew(o);
  lean_object *what = NULL;
  pthread_mutex_lock(&c->lock);
  struct box *b = box(c, n);
  if (b->count) {
    what = b->all[b->first];
    b->first = (b->first + 1) % b->most;
    b->count--;
  }
  pthread_mutex_unlock(&c->lock);
  return option(what);
}
lean_obj_res tsunagi_linux_expect(b_lean_obj_arg o, uint32_t n, uint32_t bell) {
  struct crew *c = crew(o);
  pthread_mutex_lock(&c->lock);
  struct box *b = box(c, n);
  bool there = b->count;
  whose(c, bell);
  b->waits = !there;
  pthread_mutex_unlock(&c->lock);
  return wrap(1, lean_box(there));
}
lean_obj_res tsunagi_linux_news(b_lean_obj_arg o, uint32_t bell) {
  struct crew *c = crew(o);
  lean_object *all = lean_box(0);
  pthread_mutex_lock(&c->lock);
  struct alone *t = whose(c, bell);
  while (t->many) {
    lean_object *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, lean_box_uint32(t->news[--t->many]));
    lean_ctor_set(cell, 1, all);
    all = cell;
  }
  quiet(t);
  pthread_mutex_unlock(&c->lock);
  return wrap(1, all);
}
// How tasks rest, and go on.

// The task goes on as soon as one of these is so: `fd` is ready, which is asked of epoll with `events`, the clock says `until`, there is a letter in `box`, one of `uses` has changed since `seen`.
// 0 for `events`, `box` and `uses`, and the greatest number for `until`, say that it does not wait for that. All is done with the lock of the crew. Otherwise another thread
// could go on with the task in between, and close `fd`, and then epoll would be asked about something else that has the same number by now.
// If it can go on at once, nobody is called: this thread looks for a job next.
lean_obj_res tsunagi_linux_rest(b_lean_obj_arg o, uint32_t fd, uint32_t events, uint64_t until, uint32_t n, b_lean_obj_arg p, uint64_t uses, uint64_t seen, lean_obj_arg what) {
  struct crew *c = crew(o);
  lean_mark_mt(what);
  pthread_mutex_lock(&c->lock);
  struct rest *r = place(c);
  *r = (struct rest){.what = what, .place = r->place, .age = r->age, .until = until};
  if (n) {
    struct box *b = box(c, n);
    if (b->count) {
      wake_(c, r, TOLD);
      goto done;
    }
    b->waits = false;
    b->rest = r;
    r->box = n;
  }
  if (!lean_is_scalar(p)) {
    struct common *m = lean_get_external_data(lean_ctor_get(p, 0));
    pthread_mutex_lock(&m->waiting);
    bool there = changed(m, uses, seen);
    if (!there) {
      r->common = m;
      r->uses = uses;
      r->linked = true;
      r->before = m->last;
      if (m->last) m->last->after = r; else m->first = r;
      m->last = r;
      m->crew = c;
    }
    pthread_mutex_unlock(&m->waiting);
    if (there) {
      wake_(c, r, TOLD);
      goto done;
    }
  }
  if (until != UINT64_MAX) {
    if (until <= now()) {
      wake_(c, r, LATE);
      goto done;
    }
    if (c->late == c->lates) c->heap = more(c->heap, (c->lates = c->lates ? 2 * c->lates : 16) * sizeof *c->heap);
    settle(c, ++c->late, r);
    if (c->heap[0] == r) set_timer(c);
  }
  if (events) {
    struct epoll_event e = {.events = events, .data.u64 = id(r)};
    // Mostly it knows it from the time before.
    if (epoll_ctl(c->epoll, EPOLL_CTL_MOD, fd, &e) < 0 && (errno != ENOENT || epoll_ctl(c->epoll, EPOLL_CTL_ADD, fd, &e) < 0)) wake_(c, r, FAILED + errno);
  }
done:
  pthread_mutex_unlock(&c->lock);
  return number(0);
}
// What epoll has told, with the lock.
static void look(struct crew *c, uint64_t id) {
  if (id == CALL) c->called = false;
  else if (id == TIMER) {
    uint64_t t = now();
    while (c->late && c->heap[0]->until <= t) wake_(c, c->heap[0], LATE);
    set_timer(c);
  } else wake_at(c, id, READY);
}
// With `wait` it sleeps until there is one.
lean_obj_res tsunagi_linux_next_job(b_lean_obj_arg o, uint8_t wait) {
  struct crew *c = crew(o);
  lean_object *cell, *what = NULL;
  pthread_mutex_lock(&c->lock);
  for (bool looked = false;; looked = true) {
    // Also if there is always a job, epoll has its turn now and then. Otherwise two tasks that send each other letters could keep all connections waiting.
    if (c->jobs.first && (looked || ++c->turns % 32)) break;
    bool sleeps = wait && !c->jobs.first;
    if (looked && !sleeps) break;
    struct epoll_event e[16];
    c->idle += sleeps;
    pthread_mutex_unlock(&c->lock);
    int n = epoll_wait(c->epoll, e, 16, sleeps ? -1 : 0);
    pthread_mutex_lock(&c->lock);
    c->idle -= sleeps;
    for (int i = 0; i < n; i++) look(c, e[i].data.u64);
  }
  if ((cell = c->jobs.first)) {
    lean_object *next = lean_ctor_get(cell, 1);
    what = lean_ctor_get(cell, 0);
    c->jobs.first = lean_is_scalar(next) ? NULL : next;
    if (!lean_is_scalar(next)) lean_inc(next);
    lean_inc(what);
  }
  call(c);
  pthread_mutex_unlock(&c->lock);
  if (cell) lean_dec(cell);
  if (__atomic_load_n(&strict, __ATOMIC_ACQUIRE)) prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
  return option(what);
}

#endif
// Most programs have no use for TLS. So here it is only named: `tls.c` is linked if the program has
// `Tsunagi.Tls`, which asks for it. Without that, there is no such thing.
#define TLS(name, takes, gives)                        \
  __attribute__((weak)) lean_obj_res tsunagi_tls_##name takes; \
  lean_obj_res tsunagi_linux_tls_##name takes {        \
    if (tsunagi_tls_##name) return tsunagi_tls_##name gives; \
    errno = ENOSYS;                                    \
    return failed();                                   \
  }
TLS(trust, (b_lean_obj_arg a), (a))
TLS(begin, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(identity, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(join, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(lists, (b_lean_obj_arg a), (a))
TLS(revoked, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(greet, (b_lean_obj_arg a), (a))
TLS(offer, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(agreed, (b_lean_obj_arg a), (a))
TLS(shake, (b_lean_obj_arg a), (a))
TLS(give, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
TLS(end, (b_lean_obj_arg a), (a))
TLS(take, (b_lean_obj_arg a), (a))
TLS(read, (b_lean_obj_arg a), (a))
TLS(write, (b_lean_obj_arg a, b_lean_obj_arg b), (a, b))
