# An experiment: C without reference counting

Makes C of a `tsu` program, with a runtime of its own in place of the one of Lean. It is a trial, and not part of the library. Nothing here is proved: who uses it trusts the generator and the runtime.

| File | What it does |
|---|---|
| `Steps.lean` | The steps of a program as one C function, and one struct for a task |
| `Emit.lean` | Functions of Lean as C, from the intermediate code of its compiler, without the passes that count |
| `Give.lean` | Who owns an array, so that it can be changed in its place, also one that lies in another array, in an object or in a table |
| `Copy.lean` | `copy`: for a program that means to copy an array of a cell |
| `own.h` | Memory, texts, arrays, numbers |
| `small.h` | Lean's functions on numbers of a fixed size and on floating-point numbers, taken out of the `lean.h` of Lean by `small.py` |
| `byhand.h` | The same where numbers of any size come in, and what `small.h` needs |
| `Known.lean` | The names of all functions of Lean that the headers have. Made by `small.py` too, so run it after a change of them |
| `tidy.h` | The memory of a loop that goes on for long |
| `tasks.h` | Tasks, the event loop, time limits, what a task keeps while it waits. The memory of cells: what is still of use gets a mark, a little after each task |
| `threads.h` | The same with several threads, for a program that spawns something and does not say `tsu threads 1` |
| `calls.h` | The single calls to Linux. They are those of `Tsunagi/Linux/sys.c` itself; here is only what is known without asking, and which numbers are new |
| `lean/lean.h` | In place of the one of Lean: the few things that `sys.c` needs, for the values of `own.h` |
| `Straight.lean` | All operations as `perform` has them, with the calls where they stand, and the proofs that they are the same |
| `inbox.h` | Inboxes: `tsu queue`, with one thread and with several |
| `OwnStd.lean` | Two small functions of Lean that the steps need |
| `Owners.lean` | The first trial of `Give.lean`, for counting only |

The rest are programs to try it with, tests that compare with the same program made by Lean, and measurements. `step.sh NAME MODULE` makes a program, `pair.sh`, `try.sh`, `gzcheck.sh` and `cells.sh` compare. `rands.sh FROM TO` compares functions that `rand.py` makes at random, and seed 0 is `OwnNest.lean`, with one example for each mistake that we could think of. `cellbroken.py` breaks the memory of cells on purpose and `randbroken.py` the decision of `Give.lean`, to see that the tests find it. They run in `~/.cache/tsunagi-ownership/spike`, a copy of this directory, and `lakefile.toml` has the path of the library on one computer.

An array of a cell is never copied in silence by a function that changes cells. Where it would be, no program is made, and the line is told, with the reason; `copy` says that it is meant. A function that only reads cells may copy. `OwnBad.lean` has such lines, and `bad.sh` and `words.sh` look whether they are told. `judge.sh NAME FILE` only tells, also for programs that cannot be made yet. For functions in libraries the line is missing.

What was read out of an array may be changed in its place if the array is not looked at any more, or if the next thing that happens to it is that the same place gets a new value, as `modify` does. If something wants to change what is in an array, all arrays in there must be in one place only, however deep. Only where the array goes on is that wanted of a caller: a function that takes one thing out of an array copies that one thing.

Who looks only at one part of an object does not hinder that another part is changed in its place (`shapeFor` in `Give.lean`). And an object that only some ways need is made on those ways (`sink` in `Emit.lean`): Lean makes it before they part, and each thing in it would count as being in two places.

`ways.sh NAME MODULE` shows each copy of something in a cell with the functions on the way to it, and makes the C all the same, to look at.

## Functions of Lean

- What Lean has in C and the headers do not have is an error at the line of the program that calls it, and not one of the C compiler. `OwnLack.lean` has such lines, and `lack.py` compares. `FloatArray`, `Nat.powMod`, `dbgTrace`, `Task` and all of `IO` are missing.
- `Ext.lean` lists what Lean has in C, for `small.py`. Both are run again for a new version of Lean.
- `rand.sh small` runs 332 of them with all pairs of numbers at the edges, such as the largest, `-0.0` and what is no number, and compares with Lean. Each with two inputs is also handed on as a value. `rand.sh prims` does the same for texts and bytes.

## Threads

- A thread sits on a seat. A seat has an Epoll, a list of what is ready, and tasks that stay with it. A new task goes to the seat with the fewest. As only one thread is on a seat, nothing of that needs a lock.
- If a turn of a task takes longer than 2 to 4 ms, a guard gives the seat to another thread, so that the others there go on. There are at most twice as many threads as the program says: only when all of them calculate does everybody wait.
- Cells have locks, see below. A function that uses them runs under one, so it should be short.
- What was read out of a cell is used after the lock is free, without a copy, but for arrays that are changed in their place. So a place in a cell is only used again when each thread has ended the turn in which it may have seen it. Nobody waits for that; the memory comes back later.
- `ThrProg.lean` is changed by many at once, and `thr.py` looks whether all that they read is whole. `thrmany.sh SEEDS` runs it, also with the thread sanitizer, `thrbroken.py` breaks the runtime in one place at a time, `thrsame.sh CASES LINES` compares with the program of today, and `thrspeed.sh` measures. `-DSHAKE=20` puts short waits where another thread could come in between.

## Operations out of `perform`

No operation is written by hand. `Straight.lean` takes what `perform` says, which `perform_safe` is about, works it out to straight code with each call where it stands, and proves that it is the same (`Acts.a0_same` and so on, for 140 of the 184 entries of `acts`). What goes round, such as reading to the end of a file, is written once more there, with a proof by induction. That code becomes C like every other function. This is done once, when the library is built (about 15 seconds), and not for each program. The other 44 entries wait or end the task (`waitRead`, `waitWrite`, `waitEither`, `sleepUntil`, `finish`, `exit`), and that is the runtime.

- Each call is the C of `Tsunagi/Linux/sys.c`, as it is for Lean, so the comparison with the kernel is about it too. What is left to believe is `lean/lean.h`, `calls.h`, the generator and the runtime.
- A call may say EAGAIN without asking Linux, if Epoll has told that nothing can be done. That answer is in the table.
- `AxAll.lean` counts the proofs and says which axioms they use.
- `allc.sh` makes the large programs. `tools.sh` and `toolsrun.sh` make seven small ones and run `tests/tools.py` with them: files, directories, other programs, pipes, UDP, the terminal. In all programs together, 81 of the 140 had run before TLS; nobody has counted since.
- `slow.sh` has readers so slow that Linux takes only a part, and sends more at once than one call takes. `callbroken.sh` breaks `calls.h` on purpose, `realbroken.py` breaks `sys.c`.
- `viaspeed.sh` and `storespeed.sh` compare the speed with a folder `r12` that has the last version with operations written by hand.

## Loops that go on for long

Nothing is given back while a task has its turn. So a loop that makes something large in each round needed all of it at once: 10 GB for a text of 240 KB. A function that calls itself at its end now moves together what its inputs still need, and gives back the rest, each time when 16 MB and twice what was alive have come together (`tidy.h`).

- At the end of a round nothing else is alive that the loop has made. What is older stays where it is. Only an array that was changed in its place can point from there to what is newer, and those are looked through.
- A text that a loop has for itself (`String.map`, `ByteArray.set!`) is copied once at the beginning and then changed in its place (`onlyOurs` in `Emit.lean`).
- A function that calls itself elsewhere than at its end keeps all until it is done.
- `loop.sh` and `randtidy.sh SEED` do it in almost every round and compare with Lean. `tidybroken.py loop r3` breaks `tidy.h` in eleven ways; `r3` is made by `randtidy.sh 3`. `tidyspeed.sh` measures what it costs.

## TLS

`Tsunagi/Linux/tls.c` is included as it stands. Nobody counts who has a secret connection, so:

- A session belongs to its descriptor, and ends when that is closed.
- Certificates, whom to trust and what was joined stay to the end, each different one once. So what grows is how many different ones there were, and an old private key stays in memory until the program ends.
- `cc` adds the OpenSSL of Lean for a program that takes `Tsunagi.TlsInside`.
- `ported.sh NAME...` makes programs with the ports of the tests. With `BOOST=<this folder, built>` the programs that `tests/build.py` makes come from here too.

## Locks of the cells

Cells that some function uses together are a group, and each group has one lock. The generator finds the groups (`groupsOf`). So a function needs one lock only, nobody can wait for another in a circle, and all cells that a function sees are of the same moment.

- Who has the lock of one group must not write behind a text of another (`mayGrow`): what was read out of a cell may go anywhere.
- Who waits is in the list of the group, as all cells that one waits for are in the same.
- One function that uses many cells makes one group of them all, as in `Store`.
- `scale.sh` measures `Measured` on one to four cores.
- `thr.py` has storms: the same thing again and again, without which some mistakes were found now and then only.

## Inboxes

- A letter is one block of memory with all that is in it, so sending copies once. Who receives it gets the block itself, and it is freed when the task waits without needing it any more.
- What is open goes along. What still lies in an inbox when it is closed is closed with it.
- Each inbox has a lock of its own. A task that waits for a letter is told by mail, and goes on at its own seat.
- `actors.py write` takes the program of `tests/actors.py`, `thract.sh` runs that test with it, `throne.sh` with one thread. `thr.py` uses inboxes too. `boxcost.sh` compares what a letter costs; for it, `BoxCost4.lean` is `BoxCost.lean` with `tsu threads 4`.

## Whole programs

`programs/Store` and `programs/Measured` are made as they are. `StoreProg.lean` and `MeasuredProg.lean` are copies of the two in the branch `main`, with the ports 18235, and 18298 and 18299: `step.sh store StoreProg`, `step.sh measured MeasuredProg`. `store4` and `measured4` are these with `-DTHREADS=4`, `store1` and `measured1` with `-DTHREADS=1`.

- `realtest.py` runs the tests of today with them, and `realsan.sh` does so with the sanitizers.
- `storesame.py` compares answers, files and what is asked of the disk with the program of today. With `PAUSE=1` what arrives together is the same each time, and so must be every byte.
- `realbroken.py` breaks files and signals on purpose. It does not find a race between two that ask for `usageNow`.
- `realspeed.sh` and `lineload.c` measure the speed, `memstore.sh` whether memory grows.
- A cell reserves 64 GB of addresses, so a program with cells does not start under a limit of address space (`ulimit -v`). `realtest.py` takes that limit away from the test of `Store`.
- Numbers have any size (`num.h`). One from 2^62 on is bytes, like a text, and is calculated with the GMP that Lean has; `cc` is gcc with that. A number that no memory can hold stops the program. `nums.sh` compares calculations with Lean, `numbroken.py` and `keepbroken.py` make mistakes on purpose.
- After a turn that needed more than 8 MB a thread gives back what is above its first megabyte.

Missing: floats. The memory of a cell is used again, but never given back to Linux.
