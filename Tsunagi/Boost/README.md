# Programs for a release

`lake build Some.Main:boost` makes `.lake/build/boost/NAME`, and `lake build :boost` all programs of a package. The program is the same as with `lake build`, but nothing of the runtime of Lean is in it: no counting of references, no malloc for values, no libuv. What takes its place are two things:

- **The tsu compiler** makes C of the steps of a program and of all functions of Lean that it uses. It finds out beforehand who owns an array, so that it can be changed in its place.
- **The runtime**, in C: memory in regions, numbers, texts, tasks, threads, cells and inboxes. A turn of a task takes its memory from a region, and all of it is free again with the next one.

The normal build stays on the runtime of Lean. Use it while you write and test, and this one for what goes out. `BOOST=1 ./tests/all.sh` runs the tests with it.

**What is proved and what is not.** That each operation does the same as in `perform`, with the same calls, is proved (`Straight.lean`, for 140 of 184; the others wait or end a task, and that is the runtime). The tsu compiler and the runtime are not proved. They are compared with Lean by tests, see below.

| File | What it does |
|---|---|
| `Main.lean` | The compiler as a program, which the facet `boost` in `lakefile.lean` calls |
| `Steps.lean` | The steps of a program as one C function, and one struct for a task |
| `Emit.lean` | Functions of Lean as C, from the intermediate code of its compiler, without the passes that count |
| `Give.lean` | Who owns an array, also one that lies in another array, in an object or in a table |
| `Straight.lean`, `Made.lean` | All operations as `perform` has them, with the calls where they stand, and the proofs that they are the same. And their names |
| `Std.lean` | Two small functions that the steps need |
| `own.h`, `num.h`, `byhand.h` | Memory, texts, arrays, numbers of any size |
| `small.h`, `Known.lean` | Lean's functions on numbers of a fixed size, out of its own `lean.h`, and the names of all functions that the headers have. Made by `tests/boost/headers.py` |
| `tidy.h` | The memory of a loop that goes on for long |
| `tasks.h`, `threads.h`, `inbox.h` | Tasks, the event loop, time limits, the memory of cells. The same with several threads. Inboxes |
| `calls.h`, `lean/lean.h` | The calls to Linux are those of `Tsunagi/Linux/sys.c` and `tls.c` themselves. Here is what is known without asking Linux, and the few things that these files need of a `lean.h` |

## What is different for who writes a program

- An array of a cell is never copied in silence by a function that changes cells. Where it would be, no program is made, and the error says at which line and why. `copy` (`Tsunagi/Copy.lean`) says that it is meant. A function that only reads cells may copy.
- A function of Lean that there is no C for is an error at the line that calls it: `FloatArray`, `Nat.powMod`, `dbgTrace`, `Task`, `Std.Async` and all of `IO`.
- For both, only the file with `tsu main` has lines. For a library the error names the function.
- A function that calls itself elsewhere than at its end keeps all that it makes until it is done.
- A cell reserves 64 GB of addresses, without using them. So a program does not start under a limit of address space (`ulimit -v`), cannot use `limitMemory`, and can have 64 cells at most. What a cell does not need any more is used again, but not given back to Linux.
- Certificates and private keys stay in memory until the program ends, each different one once.

- There must be a `tsu main`. An ordinary `main : IO` needs the runtime of Lean.

## To test your own functions

The tsu compiler is not proved, so it is worth trying your functions with it too, and not only with the normal build. A program with `main : IO` cannot be made this way, but one with `tsu main` can call the same functions. It says what was wrong, and its status is 1 then:

```lean
module
public import Tsunagi
public import Shop.Prices
public section
open Tsunagi

/-- The names of what is wrong. -/
def wrong : List String :=
  [("nothing costs nothing", total [] == 0), ("two are added", total [3, 4] == 7)].filterMap fun (name, good) => if good then none else some name

tsu function test -> good | bad (text : text) :=
  if wrong.isEmpty then good else bad (String.join (wrong.map (s!"wrong: {·}\n")))

tsu main
  test
    | bad => print; exit status=1
  exit status=0
```

    lake build tests && .lake/build/bin/tests
    lake build Tests:boost && .lake/build/boost/tests

If both are to say the same about many values, print what comes out and compare the two outputs.

## Ownership

What was read out of an array may be changed in its place if the array is not looked at any more, or if the next thing that happens to it is that the same place gets a new value, as `modify` does. If something wants to change what is in an array, all arrays in there must be in one place only, however deep. Who looks only at one part of an object does not hinder that another part is changed (`shapeFor` in `Give.lean`). And an object that only some ways need is made on those ways (`sink` in `Emit.lean`): Lean makes it before they part, and each thing in it would count as being in two places.

A function that calls itself at its end moves together what its inputs still need, and gives back the rest, each time when 16 MB and twice what was alive have come together (`tidy.h`). At the end of a round nothing else is alive that the loop has made. What is older stays where it is. Only an array that was changed in its place can point from there to what is newer, and those are looked through.

The memory of a region comes in pieces of 1 MB or more, straight from Linux and not from `malloc`, which would keep what is given back. A thread keeps 2 MB between two turns. Up to 8 MB more lie ready for all threads together, and go back to Linux when nobody has had anything to do for a tenth of a second. So what a program needs while it rests is mostly what is in its cells, which are not given back: a cell whose whole content is replaced again and again has the old ones beside the new one until they are gone through.

## Threads, cells and inboxes

- A thread sits on a seat. A seat has an Epoll, a list of what is ready, and tasks that stay with it. A new task goes to the seat with the fewest. As only one thread is on a seat, nothing of that needs a lock.
- If a turn of a task takes longer than 2 to 4 ms, a guard gives the seat to another thread, so that the others there go on. There are at most twice as many threads as the program says: only when all of them calculate does everybody wait.
- Cells that some function uses together are a group with one lock. So a function needs one lock only, nobody can wait for another in a circle, and all cells that a function sees are of the same moment.
- What was read out of a cell is used after the lock is free, without a copy, but for arrays that are changed in their place. So a place in a cell is only used again when each thread has ended the turn in which it may have seen it. Nobody waits for that; the memory comes back later.
- A letter is one block of memory with all that is in it. Who receives it gets the block itself.

## Calls

Epoll is asked once for each descriptor, and tells only changes. So a call may say EAGAIN without asking Linux, if nothing can be done; that answer is in the table. Whoever gets an EAGAIN from Linux must write that down with `dry`, or who waits is told at once that it is ready, again and again. And "there was less than I asked for, so there is no more" holds for connections, but not for a terminal, which gives one line at a time.

## Tests

- `tests/boost.py` makes the same functions by Lean and by the tsu compiler, and both must say the same: functions at random, large numbers, texts, 332 functions of Lean at the edges. Each once more with the memory of loops tidied all the time, and all with the sanitizers. Give it numbers for other functions than the usual: `tests/boost.py 17 18 n9`.
- `tests/storm.py` changes the same cells from many connections at once.
- `BOOST=1` makes every program of the tests this way. `BOOST_FLAGS` are for cc, such as `-O1 -g -fsanitize=thread -DCHECK`.
- After an update of Lean: run `tests/boost/List.lean` and `headers.py`, as `tests/boost.py headers` says.
- `BOOST_SAYS=1` shows what the compiler counts: who owns how many arrays, and what is copied.
