# An experiment: C without reference counting

Makes C of a `tsu` program, with a runtime of its own in place of the one of Lean. It is a trial, and not part of the library. Nothing here is proved: who uses it trusts the generator and the runtime.

| File | What it does |
|---|---|
| `Steps.lean` | The steps of a program as one C function, and one struct for a task |
| `Emit.lean` | Functions of Lean as C, from the intermediate code of its compiler, without the passes that count |
| `Give.lean` | Who owns an array, so that it can be changed in its place |
| `own.h` | Memory, texts, arrays, numbers |
| `tasks.h` | Tasks, the event loop, time limits, what a task keeps while it waits |
| `OwnStd.lean` | Small functions of Lean that the steps need |
| `Owners.lean` | The first trial of `Give.lean`, for counting only |

The rest are programs to try it with, tests that compare with the same program made by Lean, and measurements. `step.sh NAME MODULE` makes a program, `pair.sh`, `try.sh` and `gzcheck.sh` compare, and `broken.sh` breaks the decision of `Give.lean` on purpose. They run in `~/.cache/tsunagi-ownership/spike`, a copy of this directory, and `lakefile.toml` has the path of the library on one computer.

Missing: threads, TLS, inboxes, files and most other operations, floats, and numbers from 2^62 on, which stop the program. Arrays in cells are still copied when a function changes them.
