<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo.svg" alt="Tsunagi" width="360">
  </picture>
</h1>

Programs for Linux, in Lean 4, whose dealings with the kernel are checked before they run. What a program opens, it must close. Every answer that Linux can give has to be handled. If something is forgotten, Lean says so at that line, and there is no program.

```lean
tsu main
  net.listenOn port=18209
    | failed => print text="the port is in use\n"; exit status=1
  serve most=100
    | err => close it=socket; exit status=1
  http.readHead seconds=5
    | tooLong => http.refuse status=431 body="too long\n"; finish
    | late => http.answer status=408 body="too slow\n"; finish
    | gone => close it=conn; finish
  http.answer status=200 body="hello\n"
  finish
```

Leave out one of the lines with `|`, or answer twice, and this does not build. All that is not about Linux is plain Lean, so one can prove things about it too.

It is made with the thought that programs will be written by an AI and read by nobody: then the checks must find what a reader would have found.

Tsunagi itself was made together with Claude, the AI of Anthropic.

## What is here

| Place | |
|---|---|
| `Tsunagi/Linux/` | A table of what one may ask the kernel and what it can answer, and the calls themselves. It can be used alone from Lean: `Tsunagi/Linux/README.md` |
| `Tsunagi/` | The words of `tsu`, the checks, what runs a program, and the proof that every program that passes the checks keeps to the table. Also `net` (TCP), `dns` and `tls`. **How to write a program: `Tsunagi/README.md`** |
| `http/` | The package `tsunagi-http`: HTTP for small servers |
| `postgres/` | The package `tsunagi-postgres`: PostgreSQL, also over TLS |
| `programs/` | Examples: a web app for memos (`Memo.lean`, and `MemoPostgres.lean` with a database), a small database (`Store.lean`), a copy of a directory (`Mirror.lean`), `https` pages (`Fetch.lean`), load in the terminal (`Meter.lean`), accounts in PostgreSQL (`Ledger.lean`), and more |
| `tests/` | The tests |

It needs Linux 7.0 or later on x86-64, `cc` and the headers of libc (`libc6-dev`). `lake` comes with Lean, whose version is in `lean-toolchain`.

    lake build                          # checks the proofs, and builds the library
    (cd programs && lake build memo)    # makes programs/.lake/build/bin/memo
    ./tests/all.sh                      # all tests, also of the table against the kernel that runs here
    ./tests/linux/vm.sh                 # the table against newer kernels, in virtual machines; needs KVM and QEMU

## What is proved, and what is not

For every program that passes the checks, for every answer that the table allows, and at every moment (`Tsunagi/Run/Safe.lean`):

- it makes only calls that it may make. It never touches what is closed or belongs to another task;
- all that is open belongs to exactly one task, or to the server. Nothing is lost;
- what it sends reaches Linux once, whole and in its order.

The proofs use only the three usual axioms of Lean. They stand on the table. That the table is right cannot be proved: it was compared with real kernels by random calls, and [these are the ones](Tsunagi/Linux/README.md#kernels). `LIMITS.md` says more, and what else is missing.

## License

Apache License 2.0, the same as Lean: see `LICENSE`.

Whoever passes on a built program also passes on what `lake` puts into it: the runtime of Lean, and with it OpenSSL (Apache 2.0), GMP (LGPL) and others. The file `LICENSES` of Lean has their terms.
