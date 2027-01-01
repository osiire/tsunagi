# `Tsunagi.Linux`

System calls for Lean 4, together with **a table of how they may be used**. That a program keeps to the table is proved in Lean before it runs. It depends on nothing but what comes with Lean.

- A row of calls is a value, a `Talk`. That it keeps to the table whatever Linux answers can be proved as `Talk.safe`.
- A `Checked` is a `Talk` with its proof. To put some together, no new proof is needed.
- `readFile` and `saveFile` are proved, and ready to use.

## How to use it

Write this in `lakefile.toml`. It needs Linux 7.0 or later (or 6.12 or 6.18, but [without `confine`](#kernels)), `cc` and the headers of libc (`libc6-dev`).

```toml
[[require]]
name = "tsunagi"
git = "https://github.com/osiire/tsunagi"
rev = "v0.4.0"
```

```lean
import Tsunagi.Linux
open Tsunagi.Linux

def addLine (name line : String) : Checked (Except Reason Unit) := do
  let old := match ← readFile name with | .ok b => b | .error _ => .empty
  saveFile name (old ++ (line ++ "\n").toUTF8) (disk := true)

def main : IO Unit := do
  if let .error why ← (addLine "notes.txt" "hello").run then IO.println why.text
```

`tests/linux/user/Main.lean` puts calls together itself and proves that they are right. If it forgets to close something, closes it twice, or uses it after that, the proof fails.

| File | |
|---|---|
| `Spec.lean` | The table: when a call may be made (`may`), what is after an answer (`after`) and after an error (`failed`), and which errors we expect (`errors`) |
| `Sys.lean`, `sys.c` | The calls. Most are one system call each. Those that mean different things by a number, such as ioctl, prctl and setsockopt, are one for each use |
| `Data.lean` | Proofs about what is sent: nothing is lost, sent twice or out of order (`Talk.safe_kept`) |
| `Ip.lean` | Addresses, IPv4 and IPv6 |
| `Files.lean`, `Replace.lean` | Files and directories, and `Checked`. `replace` keeps who may read a file |
| `Children.lean`, `More.lean` | Starting other programs, connections inside of the computer, watching directories |

## System calls

The headers of Linux 7.0 have 385 numbers for x86-64. The calls of the table use 59 of them. Which ones they are was looked up with `strace`, since libc often takes another one than its function is called.

### Supported

A call is here if there is a use for it in the table, and not with all that it can do.

| For | System calls | In the table | |
|---|---|---|---|
| Files | `openat2 openat` | `openFile create openDir openData createIn openInput openTerminal` | Only with the flags that these need. What is below the directory of the program is kept there by `RESOLVE_BENEATH` |
|  | `read write pread64 pwrite64` | `read write recv send print output readAt writeAt` | `recv` and `send` for pipes and the terminal |
|  | `fstat newfstatat stat faccessat2` | `stat info runnable` | Kind, permissions, size and time of the last change; not the owner |
|  | `close fsync ftruncate fchmod flock fcntl` | `close sync resize setMode lock setNonblocking` | `flock` only for one alone and without waiting, `fcntl` only for `O_NONBLOCK` |
|  | `getdents64 mkdirat unlinkat rename renameat2 fstatfs` | `list makeDir remove rename move space` |  |
| Network | `socket bind listen accept4 connect shutdown` | `socket udp localSocket bind bindUdp bindLocal listen accept connect connectLocal endSending` | TCP and UDP over IPv4 and IPv6, and streams inside of the computer (`AF_UNIX`). `shutdown` only for sending |
|  | `sendto recvfrom getpeername` | `send recv sendTo receiveFrom peer peerAddress` |  |
|  | `setsockopt getsockopt` | `setOption problem peerUser` | `SO_REUSEADDR SO_REUSEPORT SO_SNDBUF SO_RCVBUF TCP_NODELAY SO_KEEPALIVE` and the times for it, `IPV6_V6ONLY`; to read, `SO_ERROR SO_PEERCRED` |
| Waiting | `epoll_create1 epoll_ctl epoll_wait` | `epollCreate epollCtl epollWait` |  |
|  | `inotify_init1 inotify_add_watch` | `notices watchDir` | Directories only |
| Programs and signals | `clone execve dup2 pipe2` | `spawn pipe` | `clone` and not `clone3`, which the filters of Docker and Kubernetes forbid |
|  | `waitid pidfd_send_signal` | `outcome signal` | For programs that we have started, by a descriptor and not by a number |
|  | `rt_sigaction rt_sigprocmask dup3` | `signals` | SIGINT, SIGTERM and SIGHUP |
| Threads | `eventfd2 futex timerfd_create timerfd_settime` | `crew bell thread hand nextJob rest openBox endBox closeBox post poll expect news common update attempt watch` | `futex` by way of libc. `crew` also makes an epoll of its own |
| The program itself | `prctl prlimit64 getrusage` | `setProcess setLimit usage` | `PR_SET_NAME PR_SET_NO_NEW_PRIVS PR_SET_DUMPABLE`; limits for memory, open files, processes, size of a file and processor time |
|  | `landlock_create_ruleset landlock_add_rule landlock_restrict_self` | `confine` | One fixed set of rules, for files: what is below the directory of the program, `/etc/resolv.conf`, `/etc/hosts` and `/proc/self/statm` to read them, and the names in `/proc/self` |
| The rest | `clock_gettime getrandom sysinfo ioctl` | `clock now random system windowSize rawOn rawOff` | `clock` is in milliseconds since 1970, `now` since the start of the computer. `ioctl` only for the terminal: `TIOCGWINSZ TCGETS TCSETS` |

`arguments` and `environment` are not calls of their own: the first reads `/proc/self/cmdline`, the second asks libc. TLS is OpenSSL, which never touches what is open.

libc and the runtime of Lean make 20 more by themselves, for memory, threads, signals and their start. They are not in the table: `clone3 mmap munmap mprotect madvise brk exit exit_group rseq set_robust_list set_tid_address arch_prctl sigaltstack gettid getcpu access open statx rt_sigreturn tgkill`. Three more, `epoll_pwait io_uring_setup io_uring_enter`, are made by libuv, which only begins if the program takes `Std.Async` or is not made by `tsu` (`runtime.c`).

### Not supported

These 301 have no entry in the table, so nothing here makes them. Lean's own `IO` can still make some, and the table does not know of it.

| For | System calls |
|---|---|
| Older or other forms of calls above | `creat lstat poll select pselect6 ppoll epoll_create epoll_pwait2 accept pipe eventfd inotify_init dup fork vfork wait4 getdents mkdir rmdir unlink renameat chmod fchmodat fchmodat2 faccessat truncate statfs fdatasync getrlimit setrlimit time gettimeofday` |
| Position in a file, and several pieces at once | `lseek readv writev preadv pwritev preadv2 pwritev2` |
| From one descriptor to another without copying | `sendfile splice tee vmsplice copy_file_range` |
| Space and cache of files | `fallocate fadvise64 readahead sync_file_range sync syncfs cachestat` |
| Owner, times and other attributes of files | `chown fchown lchown fchownat utime utimes futimesat utimensat umask file_getattr file_setattr setxattr lsetxattr fsetxattr setxattrat getxattr lgetxattr fgetxattr getxattrat listxattr llistxattr flistxattr listxattrat removexattr lremovexattr fremovexattr removexattrat` |
| Links and special files | `link linkat symlink symlinkat readlink readlinkat mknod mknodat name_to_handle_at open_by_handle_at` |
| The directory where the program runs | `getcwd chdir fchdir chroot` |
| Watching files: the rest | `inotify_rm_watch fanotify_init fanotify_mark` |
| Network: the rest | `sendmsg recvmsg sendmmsg recvmmsg socketpair getsockname` |
| Clocks and timers | `nanosleep clock_nanosleep clock_getres alarm getitimer setitimer timer_create timer_settime timer_gettime timer_getoverrun timer_delete timerfd_gettime times` |
| Setting the clock | `settimeofday clock_settime clock_adjtime adjtimex` |
| Signals: the rest | `kill tkill rt_sigpending rt_sigtimedwait rt_sigqueueinfo rt_tgsigqueueinfo rt_sigsuspend pause signalfd signalfd4 restart_syscall` |
| Processes: the rest | `execveat pidfd_open pidfd_getfd close_range kcmp getpid getppid getpgrp getpgid setpgid getsid setsid ptrace process_vm_readv process_vm_writev process_madvise process_mrelease personality acct` |
| Users, groups and rights | `getuid geteuid getgid getegid getresuid getresgid getgroups setuid setgid setreuid setregid setresuid setresgid setfsuid setfsgid setgroups capget capset` |
| Locking oneself in: the rest | `seccomp unshare setns listns lsm_get_self_attr lsm_set_self_attr lsm_list_modules` |
| Shared memory, queues and semaphores | `shmget shmat shmctl shmdt memfd_create memfd_secret semget semop semtimedop semctl msgget msgsnd msgrcv msgctl mq_open mq_unlink mq_timedsend mq_timedreceive mq_notify mq_getsetattr` |
| Memory | `mremap msync mincore mlock mlock2 mlockall munlock munlockall remap_file_pages pkey_mprotect pkey_alloc pkey_free mseal map_shadow_stack userfaultfd mbind set_mempolicy get_mempolicy set_mempolicy_home_node migrate_pages move_pages` |
| Threads and the scheduler | `futex_wait futex_wake futex_requeue futex_waitv get_robust_list membarrier rseq_slice_yield sched_yield sched_setparam sched_getparam sched_setscheduler sched_getscheduler sched_setattr sched_getattr sched_get_priority_max sched_get_priority_min sched_rr_get_interval sched_setaffinity sched_getaffinity getpriority setpriority ioprio_set ioprio_get` |
| Files without waiting | `io_setup io_destroy io_getevents io_pgetevents io_submit io_cancel io_uring_register` |
| Keys | `add_key request_key keyctl` |
| Mounting | `mount umount2 pivot_root open_tree open_tree_attr move_mount fsopen fsconfig fsmount fspick mount_setattr statmount listmount quotactl quotactl_fd swapon swapoff` |
| Running the computer | `reboot uname sethostname setdomainname syslog vhangup init_module finit_module delete_module kexec_load kexec_file_load iopl ioperm modify_ldt ustat sysfs` |
| Watching the kernel | `bpf perf_event_open uprobe uretprobe` |
| A number, but nothing behind it any more | `uselib _sysctl create_module get_kernel_syms query_module nfsservctl getpmsg putpmsg afs_syscall tuxcall security set_thread_area get_thread_area epoll_ctl_old epoll_wait_old vserver lookup_dcookie` |

## Kernels

The table agreed with these, all on one computer with x86-64:

| System | Kernel | Last compared | Where | Tests |
|---|---|---|---|---|
| Ubuntu 26.04 LTS | 7.0.0-56.56 | 2026-12-26 | the computer itself | all (`tests/all.sh`) |
| Ubuntu 26.10 | 7.3.0-23.23 | 2026-12-28 | virtual machine | only the comparison (`tests/linux/vm.sh`) |
| Fedora 45 | 7.3.11-300.fc45 | 2026-12-28 | virtual machine | only the comparison (`tests/linux/vm.sh`) |
| Amazon Linux 2023 | 6.12.120-145.220.amzn2023 | 2026-12-31 | virtual machine | the comparison (`tests/linux/vm.sh`), without what `confine` promises; the others once by hand, those with `confine` with it taken out |
| Amazon Linux 2023 | 6.18.65-135.196.amzn2023 | 2026-12-28 | virtual machine | the comparison (`tests/linux/vm.sh`), without what `confine` promises; the others once by hand, those with `confine` with it taken out |

**On 6.12 and 6.18 `confine` always fails**, with error 95: only since 7.0 can Linux do it for all threads at once, and for one thread alone it would be no protection. The rest of the table holds. A program that ends when `confine` fails, as `programs/Calendar/` and `programs/Status/` do, does not start there. If you go on without it, `harden` reaches the other threads only before their next job, and not at once; and let systemd or the container keep the program away from other files.

What a file system answers can differ too: on XFS, `rename` over a directory that is not empty is error 17 and not 39. The comparison in Amazon Linux runs on XFS.

## Limits

- **That the table is right cannot be proved.** It was compared with the kernels below, by random calls (`tests/linux/real.sh`).
- `Talk.run` also runs a `Talk` without a proof. Where it matters, ask for a `Checked`.
- There are 88 calls, and 15 more for TLS. Those are not the kernel but the OpenSSL of the computer, and are not compared; `tls.c` is linked only into programs that use it. There is no shared memory, no `sendfile`, and no way to change the owner or the time of a file.
- `spawn` (starting another program) and `confine` (landlock) are one function in `sys.c` that makes several system calls. Their order is not part of the proof.
- `thread` starts a thread that runs a `Duty`, and `crew` makes the line over which it gets jobs (`hand`, `nextJob`). Who has an epoll of its own asks for the `bell` of a crew, an eventfd, which is readable when there is a letter or a change that it has asked for (`expect`, `watch`). There is one for each crew. That threads which are safe by themselves are safe together, in whatever order their calls come, is proved in `Threads.lean`. Each begins with nothing open, and what it opens is its own, until it goes to another one with a job. The instance `Carried` says what is open in these. The table lets it go only if it is as `Carried` says and epoll does not watch it any more (`epollCtl` with `.remove`), and whoever gets it has it in just that state. On the way nobody has it. The proof takes one call at a time, as the kernel does with its table of what is open. The line itself is C with a lock, and `tests/linux/races.sh` looks for mistakes in it. Lean's own `Task` makes calls that the table does not know, so it is not used.
- `openBox`, `endBox`, `closeBox`, `post`, `poll`, `expect` and `news` are the inboxes. They are nothing of the kernel, but stand in the table as something open with a number of its own, from 2^31 on, which Linux never gives to a descriptor. So what is proved of a connection, that one has it and that it is closed, holds for an inbox too. What is open can be sent with `post`: if the answer is 0, the sender does not have it any more, and whoever gets it from `poll` has it. `endBox` lets nothing more in and gives out all that still lies there, so that it can be closed before `closeBox`.
- `rest` is how a task waits without a thread. It takes the task with all that it has open, and nobody has that until `nextJob` gives it to some thread, as with `hand`. It says what the task waits for: that something open is ready, a time, a letter in an inbox, a change of cells, or several of these, and the first one counts. What it waits for must be among what the task has, so nobody can close it meanwhile. Inside of `crew` there is an epoll for this, with a timer and an eventfd, and all threads that wait for a job sleep in it. These three are no part of the table, as the lock is none: no number of them ever comes out. `nextJob` also says why the task goes on. Nothing that is proved stands on that: if it were wrong, the task would look too early, or too late.
- `common` makes a place for a value that all threads share, and `update` puts there what a function makes of it, with a lock. Only values lie there, so nothing changes in what is open. The function can only calculate, so nobody waits for anything while it has the lock, and as there is just one, two threads cannot wait for each other. `attempt` is the same, but the function may say that it is too early. It also gives a number for the moment at which it looked. With that, `rest` waits for a change, and `watch` asks for the bell. Both ask whether something has changed since that moment, so nothing that comes between the look and the wait is missed. Each cell has one of 64 bits, by its name, and a change wakes those who have named its bit. That no two change it at once is C, which `tests/linux/races.sh` tries, and not proved.
- A signal is written into a pipe by a handler. The end that it writes to is not in the table.
- **It is for Linux 7.0 and later, and for 6.12 and 6.18 without `confine`.** Much of it should work on others before 7.0, but that was not tried, and the version is not looked at. `confine` is an error on a kernel that cannot do it for all threads, which is any before 7.0.
- Only what is opened by the calls here is in the table. Files opened with Lean's own `IO` (such as `IO.FS.Handle`) are not: nothing is checked or proved about them, and `reach` does not limit them.
- Unless something else is said, the name of a file leads nowhere but below the directory where the program runs. With `(reach := .anywhere)` it can be any. The call says which of the two it is.
- There is no event loop for many connections here. `import Tsunagi` has one (`Tsunagi/README.md`).

In a proof, give `simp` the names `may.eq_def` and `after.eq_def`, not `may` and `after`. Otherwise Lean makes a large function that only the proof uses, and `cc` needs some ten seconds for it.
