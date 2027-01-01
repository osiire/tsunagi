# An experiment: C without reference counting

Makes C of a `tsu` program, with a runtime of its own in place of the one of Lean. It is a trial, and not part of the library. Nothing here is proved: who uses it trusts the generator and the runtime.

| File | What it does |
|---|---|
| `Steps.lean` | The steps of a program as one C function, and one struct for a task |
| `Emit.lean` | Functions of Lean as C, from the intermediate code of its compiler, without the passes that count |
| `Give.lean` | Who owns an array, so that it can be changed in its place |
| `Copy.lean` | `copy`: for a program that means to copy an array of a cell |
| `own.h` | Memory, texts, arrays, numbers |
| `tasks.h` | Tasks, the event loop, time limits, what a task keeps while it waits. The memory of cells: what is still of use gets a mark, a little after each task |
| `OwnStd.lean` | Small functions of Lean that the steps need |
| `Owners.lean` | The first trial of `Give.lean`, for counting only |

The rest are programs to try it with, tests that compare with the same program made by Lean, and measurements. `step.sh NAME MODULE` makes a program, `pair.sh`, `try.sh`, `gzcheck.sh` and `cells.sh` compare, and `cellbroken.py` breaks the memory of cells and `broken.sh` the decision of `Give.lean` on purpose. They run in `~/.cache/tsunagi-ownership/spike`, a copy of this directory, and `lakefile.toml` has the path of the library on one computer.

An array of a cell is never copied in silence by a function that changes cells. Where it would be, no program is made, and the line is told, with the reason; `copy` says that it is meant. A function that only reads cells may copy. `OwnBad.lean` has such lines, and `bad.sh` and `words.sh` look whether they are told. `judge.sh NAME FILE` only tells, also for programs that cannot be made yet. For functions in libraries the line is missing.

Missing: threads, TLS, inboxes, files and most other operations, floats, and numbers from 2^62 on, which stop the program. The memory of a cell is used again, but never given back to Linux.
