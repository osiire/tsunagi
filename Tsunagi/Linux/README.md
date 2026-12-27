# `Tsunagi.Linux`

System calls for Lean 4, together with **a table of how they may be used**. That a program keeps to the table is proved in Lean before it runs. It depends on nothing but what comes with Lean.

- A row of calls is a value, a `Talk`. That it keeps to the table whatever Linux answers can be proved as `Talk.safe`.
- A `Checked` is a `Talk` with its proof. To put some together, no new proof is needed.
- `readFile` and `saveFile` are proved, and ready to use.

## How to use it

Write this in `lakefile.toml`. It needs Linux 7.0 or later, `cc` and the headers of libc (`libc6-dev`).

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

## Kernels

The table agreed with these, all on one computer with x86-64:

| System | Kernel | Last compared | Where | Tests |
|---|---|---|---|---|
| Ubuntu 26.04 LTS | 7.0.0-56.56 | 2026-12-26 | the computer itself | all (`tests/all.sh`) |
| Ubuntu 26.10 | 7.3.0-23.23 | 2026-12-27 | virtual machine | only the comparison (`tests/linux/vm.sh`) |
| Fedora 45 | 7.3.11-300.fc45 | 2026-12-27 | virtual machine | only the comparison (`tests/linux/vm.sh`) |

## Limits

- **That the table is right cannot be proved.** It was compared with the kernels below, by random calls (`tests/linux/real.sh`).
- `Talk.run` also runs a `Talk` without a proof. Where it matters, ask for a `Checked`.
- There are 77 calls, and 13 more for TLS. Those are not the kernel but the OpenSSL of the computer, and are not compared; `tls.c` is linked only into programs that use it. There is no shared memory, no `sendfile`, and no way to change the owner or the time of a file.
- `spawn` (starting another program) and `confine` (landlock) are one function in `sys.c` that makes several system calls. Their order is not part of the proof.
- `thread` starts a thread that runs a `Duty`, and `crew` makes the line over which it gets jobs (`hand`, `nextJob`) and gives answers (`report`, `reports`). `reports` never waits: the `bell`, an eventfd, is readable when there is something. That threads which are safe by themselves are safe together, in whatever order their calls come, is proved in `Threads.lean`. Each begins with nothing open, and what it opens is its own, until it goes to another one with a job or an answer. The instance `Carried` says what is open in these. The table lets it go only if it is as `Carried` says and epoll does not watch it any more (`epollCtl` with `.remove`), and whoever gets it has it in just that state. On the way nobody has it. The proof takes one call at a time, as the kernel does with its table of what is open. The line itself is C with a lock, and `tests/linux/races.sh` looks for mistakes in it. Lean's own `Task` makes calls that the table does not know, so it is not used.
- A signal is written into a pipe by a handler. The end that it writes to is not in the table.
- **It is for Linux 7.0 and later.** Much of it should work before that, but it was not tried, and the version is not looked at. `confine` is an error on a kernel that cannot do it for all threads, which is any before 7.0.
- Only what is opened by the calls here is in the table. Files opened with Lean's own `IO` (such as `IO.FS.Handle`) are not: nothing is checked or proved about them, and `reach` does not limit them.
- Unless something else is said, the name of a file leads nowhere but below the directory where the program runs. With `(reach := .anywhere)` it can be any. The call says which of the two it is.
- There is no event loop for many connections here. `import Tsunagi` has one (`Tsunagi/README.md`).

In a proof, give `simp` the names `may.eq_def` and `after.eq_def`, not `may` and `after`. Otherwise Lean makes a large function that only the proof uses, and `cc` needs some ten seconds for it.
