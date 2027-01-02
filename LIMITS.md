# Limits

## What the proofs do not say

- That the table (`Tsunagi/Linux/Spec.lean`) is right. `tests/linux/real.sh` makes random calls on the kernel that runs, and looks whether the answers are in the table. That was done with [these kernels](Tsunagi/Linux/README.md#kernels), all on one computer, and with most of them only this comparison was made, not the other tests. The proofs hold also for error numbers that are not in the table, but not if a call that succeeds comes to mean something else.
- That the C code (`Tsunagi/Linux/sys.c`, `tls.c`), the compiler and the runtime of Lean are right. When a program starts, the runtime makes calls of its own that the table does not know, and starts a thread of its own, in which the program runs. (A second one, for libuv, is only there if the program takes `Std.Async`: `Tsunagi/Linux/runtime.c` puts itself in the place of a part of the runtime for that.) `Prog.run` tells the runtime not to count who uses the program (`Runtime.markPersistent`), since it stays to the end. That this is safe is believed.
- That what is sent to an inbox arrives, and in its order. Its type is proved, and that something open is lost nowhere there, and nowhere on the way to another thread, and is never with two at once. The rest was tried.
- That the threads hand each other their jobs rightly. This is a lock, a list, the inboxes, the place for shared cells, and an epoll in which those wait that have nothing to do, in `sys.c`. What libc does for the lock and for memory (`futex`, `mmap`) is not in the table. `tests/linux/races.sh` looks for races, but sees only what happens while it runs, and not into the runtime of Lean.
- That a program ever gets on or comes to an end.
- That a function in another file runs as it was proved, if that file has an `attribute [local csimp]` whose theorem rests on an `axiom` or `sorry`. Lean does not write down that there was one, so nobody sees it from outside. In the file of the function itself it is noticed, and so is a `csimp` that is not `local`.
- What comes in: that a program puts together rightly what it has received, or what a file holds.
- That the other side gets what Linux has taken. If the connection breaks off, it is lost.
- That what `gzip` packs can be unpacked again, and that it unpacks rightly. `tests/pack.py` compares both with zlib. Proved is only that it never unpacks more than it was told to (`unpacked_most`).
- That what reads and writes Protocol Buffers, and what `protoc-gen-tsunagi` makes, do as `protoc` does. `tests/plugin.py` compares both.
- That HTTP/2 is spoken rightly. It was tried with grpc-go, curl and h2spec. That each call is ended once by the program is seen to by the types; that its end reaches the other side is not.
- That `sha256` and `base64` are right. `tests/postgres.py` compares them with Python.
- That `Decimal.div`, `round` and `ofRat` do as each way to round says. It is proved how near they are for whole numbers (`Decimal.divide_near`, `divide_half`), and for `ofRat` (`ofRat_near`); the rest `tests/exact.py` compares with Python.
- That OpenSSL is right, and that it is used rightly. That a `secure` connection has shown a good certificate is how it is made, not a theorem.

## Programs for a release

These are about `lake build Some.Main:boost` ([`Tsunagi/Boost`](Tsunagi/Boost/README.md)).

- The tsu compiler and its runtime are not proved. Proved is that each operation makes the same calls as in `perform` (140 of 184; the others wait or end a task). So that nothing is done twice, lost or done by two at once holds for the normal build by proof, and here by tests: those for all programs, functions at random that are compared with Lean, and the sanitizers of `cc`. Nothing looks at the calls while the program runs.
- It is new, and no program in use was made with it yet.
- `FloatArray`, `Nat.powMod`, `dbgTrace`, `Task`, `Std.Async` and `IO` are missing. What is missing is an error when the program is built.
- Errors about copies and missing functions have a line only in the file with `tsu main`. For other files they name the function. And a function that only reads cells may copy an array without an error.
- Each cell reserves 64 GB of addresses. So there can be 64 at most, the program does not start under a limit of address space (`ulimit -v`), and `limitMemory` is an error. What a cell does not need any more is used again, but never given back to Linux.
- A turn of a task gives nothing back before it ends. A function that calls itself at its end is tidied in between; one that does so elsewhere keeps all that it makes until it is done.
- Certificates and private keys stay in memory until the program ends, each different one once.
- A number that no memory can hold ends the program.
- An ordinary program with `main : IO` cannot be made this way, and `lake build :boost` stops at one. [`Tsunagi/Boost/README.md`](Tsunagi/Boost/README.md#to-test-your-own-functions) says how to test functions.

## Linux

- Only 7.0 and later, and 6.12 and 6.18 without `confine`, which always fails there. Other kernels before 7.0 were not tried. Only x86-64 is tried.
- There is no shared memory, no `sendfile`, and no way to change the owner or the time of a file.
- `write` to the standard output waits if the reader is slow, and all tasks wait with it.
- `log` (`Tsunagi.Log`) writes to the standard output only. It makes no files of its own and does not cut or remove old ones: that is for systemd, Docker or whoever reads. What still waits is lost if the program is killed or breaks down. A line can be missing with nobody saying so if writing failed and nothing was logged after that.
- After an error while writing, `log` does not know how much of a piece was taken, so up to all of its lines may be missing. This happens if somebody has made the standard output `O_NONBLOCK`. The line `log.unsure` says how many at most.
- If nobody reads what `log` writes, one of the threads waits there and does nothing else. Without `log.keep`, `log.exit` waits for the reader without a limit.
- `metrics` (`Tsunagi.Metrics`) keeps its numbers in memory: with a new start they begin at 0, which Prometheus knows how to handle. They are whole numbers, and times are whole milliseconds, so the sum of many short ones is too small. A histogram is for times only. There are no summaries, no exemplars, no OpenMetrics and nothing that is sent by itself (push, OpenTelemetry). While the page is written one thread is busy, and nobody else can use a cell. Two metrics whose names are the same for Prometheus, such as `a.bC` and `a.b_c`, are not noticed when the program is built: the second one is not counted, and `tsunagi_metrics_lost_total` says so.
- What Linux says of the program is only processor time, memory, what is open, and its begin. There is no limit for what may be open beside it, and nothing about the computer as a whole: that is for `node_exporter`. A page of memory is taken to have 4096 bytes, as on x86-64.
- After `confine` the program can also read `/proc/self/statm` and the names in `/proc/self`. One number stays open for that, which nobody can read or write with, and which is not in the table.
- `harden` forbids new rights to each program that is started from then on, whichever thread starts it. But of the threads themselves Linux keeps it one by one: one that is calculating when `harden` is said has it only at its next job. That matters only for what a thread could do by itself, and nothing here does such a thing.
- A `log.Fields` can have any names in it, as nobody checks them when the program is built. If a line takes two of them, and both have the same name in them, it is there twice.
- A name in `.log.conf` that no line has, such as `level shop.ordr`, is no error, since the program has no list of its names.
- `tsu config` (`Tsunagi.Config`) does not notice a wrong name in the environment, such as `SHOP_PROT`, since it only asks for the names that it knows. It reads the settings once and not again. There is no list of a `structure` (`server.1.port`), no `Option` of one, no empty text or list as a value, and no `structure` with parameters. A line in the file that the environment overrides is not looked at beyond its name. Nothing says so if others may read a file with a secret in it.
- `tsu schedule` (`Tsunagi.Schedule`) is for one program while it runs. It does not know what was missed before it began, and if the same program runs three times, each does the job. There is no list of the jobs, none can be added while the program runs, and a job that hangs is not stopped: `after` in it has to see to that. There are only fixed distances from UTC, and no zones with summer time. `L` is the only thing of Quartz that is there beyond `cron`: no `W`, no `#`, and no other choice for times that were missed.
- That the job begins in time is not proved, only which moment is next and that no wait goes past it. If the computer sleeps or the clock is set, it can be up to 30 seconds late. This was tried only as a calculation, and not by setting the clock of a computer.
- That a `Secret` stays secret is seen to only as far as that there is no `Shown`, `ToString` or `Repr` for it. If a line of the file is a piece of a secret that looks like `name = value`, the message about it repeats the name.
- `killChild` ends the program that was started, not those that it has started in turn. They do not end by themselves when this program ends.
- `command.run` keeps all that the program writes in memory, `most` bytes of each at most. If the program writes `tooMuch` and has begun others that still hold its errors, the `errors` are empty then. If the program has begun others that still hold its output, `command.run` waits for them too, until the time is over.
- What was tried in a container is little: `tests/docker.py` starts programs and asks for names there, with the usual filter of Docker. It was not tried in Kubernetes itself.
- After `kill -9` the terminal stays as it was changed.
- All tasks go on in any of the threads (four, if nothing else is said). If as many calculations as there are threads take long at the same time, all others wait for them, `main` too. Each agreement of a TLS connection with `agree` is such a calculation: with an RSA key of 2048 bits about half a millisecond, of 4096 bits 2.5. Nobody can keep a thread free for something. A `handle` cannot go to another thread, so nobody can wait with one open, unless the program has one thread.
- A spawned task cannot be stopped from outside. How many wait for a thread is not limited: whoever uses `spawn` again and again can fill the memory. A part that waits for a client has no thread meanwhile, but one that calculates or waits for a disk keeps it. Each thread has a stack of 1 GB. Only what is used of it takes memory, but `limitMemory` counts all of it, so with four threads take more than 6 GB there, or the program soon gets no more.
- A task moves to another thread only where it waits. All that rest there are in one list with one lock, which is C and tested (`tests/rest.py`, `tests/linux/races.sh`), and not proved: that each goes on when it should, and not before. In a small server that only reads and answers, one wait costs about 3 microseconds more than with one thread (14.5 in place of 11.4 for a request, on one efficiency core), and with four threads on four cores about 5 (16.2 in place of 11.5), as they also wait for that lock. A server over `http` on one core answers about 15% fewer requests with four threads than with one (34,500 in place of 40,300 a second for a short text, 64 connections). On four cores four threads give 96,700, and four processes with one thread each 157,000. More than four were not measured. `log.keep` writes from any thread: then each line costs more, as its values go through a shared cell. It writes at most once in a millisecond, so a line can be that late, and what was logged in the last millisecond before a plain `exit` is lost.
- A program is over with `main`, and nobody asks the other tasks first. What they had begun, such as a file half written, stays as it is then. With `finish` in `main` also lines that `log` has not yet written are lost.
- All cells have one lock together, if anything is spawned. If many threads change them all the time, they wait for each other; how much that costs was not measured. That somebody comes in between two uses of a cell is not found when the program is built. Who waits with `updateWhen` is not in a row: all look again at each change of their cells, which costs the more the more there are, and nobody is sure to be next. That a change wakes them is C and tested (`tests/when.py`), and not proved. A program that spawns anything has four threads, with their memory, also if that is only a task that sleeps: `tsu threads 1` says otherwise.
- Nobody watches actors: there is no supervision, no list of them, and no way to stop one from outside. If two wait for each other, nothing says so. The program does not wait for them at its end. That all of them get their turn is tried (`tests/actors.py`), not proved.
- An address that a program makes up itself, or takes from an inbox of another kind by way of `To`, can end the program that receives there. The types do not forbid that. What `send` cannot deliver is not counted anywhere: look at `full` and `gone`. How many inboxes there are is not limited.
- `saveFile` and `saveToDisk` write to a file with a name of its own first, `NAME.1a2b3c4d.new`. If the program is killed just then, that file stays, and nobody removes it.

## Network

- `dns.connectTo` tries one address after the other, IPv4 first, and not at the same time. IPv6 was tried only within one computer and its own network.
- `dns` finds names as libc does with `hosts: files dns`: `tests/docker.py` compares both. What is different: `/etc/nsswitch.conf` is not read, so there is no mDNS (`.local`), no LDAP and nothing else of that kind. If nothing is said, a server is asked three times and has one second each time, where libc asks twice and waits five seconds; the next server comes after that, and not in between. Of the options only `ndots`, `timeout` and `attempts` count, not `rotate`, and neither do `sortlist`, `LOCALDOMAIN` and `RES_OPTIONS`. Without `search` the domain of this computer is not taken in its place. The IPv4 addresses always come first. A server with a zone (`fe80::1%eth0`) is left out. If there is no server in the file, 127.0.0.53 is asked, where libc takes 127.0.0.1.
- Nothing is kept: both files are read, and the servers asked, each time anew.
- After `confine`, `/etc/resolv.conf` and `/etc/hosts` can be read only as long as they are the same files. If something puts a new one in their place, as a DHCP client does, it counts as empty: `dns.server` is 127.0.0.53 then.
- The zone of an IPv6 address is a number (`fe80::1%2`), not a name.
- After an error while sending, what the other side had sent before is lost.
- If a server closes a connection because its client was silent for `idle` seconds, or because the server ends, a request may be on its way just then, and is lost. HTTP/1.1 has no way around that; `http/README.md` says what to do behind a load balancer. And if a program puts an `http.client` into an inbox and closes that with the client in it, the client stays counted for `http.limitIdle`.
- HTTP for servers is HTTP/1.1 and 1.0. HTTP/2 is there for gRPC alone. There is no WebSocket, and of the ways to pack only gzip. What a client sends packed is handed over as it is: a program that wants to can look at `content-encoding` and take `gzip.unpack`. Of several ranges at once the client gets the whole file. A date in `If-Modified-Since` counts only if it is the same as ours, and `If-Unmodified-Since` is not looked at.
- A file of a form (`http.storeForm`) is on the disk when it is `got`, but the directory is not told to write down its name at once: after a power cut the file may be missing, though a table knows it. If the program ends in the middle of a form, or before it has kept the names, files stay in the directory that nobody knows. Nothing removes them. How much one user or all together may store is for the program to say.
- What is in a file that was sent is not looked at, neither for its type nor for viruses. `filename*` in a form is not read, as the standard says; browsers do not send it. A name with a real `%22` in it becomes one with a quotation mark, since browsers write both in the same way.
- An upload that breaks off begins anew: there is no way to go on with it. A download can go on.
- It is proved that `json.read` reads what `line` wrote as the same again, but not that both keep to the standard for JSON: that was compared with Python. JSON is read as a whole, not piece by piece. `tsu json` turns it into a `structure`, but not into a type with itself inside, one that needs another type, or an `inductive` whose words have values. A default of a `structure` does not count there: what is no `Option` must be sent. The types for TypeScript were compared with what they should be, but no TypeScript compiler has read them. For a type that has an `Option json.Value` in it there is no proof that it is read as it was written, since nobody can tell whether a `null` was there.
- A range of a file is reached by reading all that comes before it, since there is no `seek` for a `file`. The other tasks go on meanwhile.
- `http.replyFile` tells versions of a file apart by its size and the second in which it was changed. It gives no tag to a file that was changed in this second or the one before, but a file that keeps both, for example after `touch -d`, looks the same.
- `gzip.unpack` needs all of its input at once, and keeps a thread busy meanwhile. That is about 10 ms for a megabyte of text, but somebody can write a megabyte that takes more than half a second. So do not take more from strangers than is needed.
- `http` packs from 1000 bytes on, about 4 ms for 64 KB, and a thread is busy meanwhile. If as many pack at once as there are threads, all others wait that long, and with `tsu threads 1` they always do.
- `http.drain` cannot tell a client in the middle of its answer that the connection will end after it, if the answer had begun before. If that client asks again in this very moment, it gets no answer. The same holds for one that asks again just as it is let go. Browsers then ask once more by themselves, but not for a `POST`. An answer in pieces is not cut off by itself: the program ends it when `httpEnd.ending` says so. `drain` waits for who has a seat of `door`, and not for what they have spawned.
- That an `updateWhen` in which a browser listens reads `httpEnd.ending` too is not checked. If it does not, `http.drain` waits for that browser until its time is over.
- An `orRead` in the middle of an answer notices at once that a client has closed the connection. That a computer has vanished without a word, such as a telephone without a network, is seen only when something is sent to it, and then only after some time. A client that ends its side and still listens (`nc -N`) counts as gone. Each browser that listens holds one of the seats of `door`.
- The access log (`httpLog`) has the format of `Tsunagi.Log`, and not that of Apache or nginx. Behind a proxy, `client` is the proxy: `X-Forwarded-For` is not looked at. If the log was off when a request came, its answer has no line. A connection that never becomes a request, such as one without an agreement over TLS, has none either. `grpc` has no such log.
- `httpMetrics.keep` answers one after the other, without TLS and without asking who somebody is. Whoever connects and says nothing holds it up for two seconds. What a program does not count is missing: nobody says that `httpMetrics.answered` was forgotten. It was tried with Prometheus 3.5 and Grafana 12.1, on one computer. `grpc`, `postgres`, `rmq` and `redis` count nothing by themselves.
- `httpClient.get` and `programs/Fetch/Main.lean` ask with HTTP/1.0, only with `GET`, with one request for each connection, and does not follow an answer that names another place. `programs/Proxy/Main.lean` and `http.relay` also end the connection after each answer.
- To answer a request from `http.readHead` that was not read to its end, take `http.refuse` and not `http.answer`, or the client may see an error instead. The types do not ask for this. With `http.nextRequest` the library sees to it.
- `http` knows what Linux took of an answer, not what the client has read. If the client goes in the middle of a piece, `bytes` leaves out that piece as a whole, and an answer from `http.reply` is mostly one piece. The parts for one request to a connection (`http.answer`, `http.sendFile` and so on) do not say it at all.
- `problem.safeText` in `postgres` goes by the code. A function in the database that raises an error of its own with a code of PostgreSQL's can still put a value into its message.

## PostgreSQL

- It was tried with 18.7 alone, and over TLS only within one computer, not with a database of a provider.
- Over TLS there is no certificate for the client, and the password is not tied to the connection (`scram-sha-256-plus`), so all rests on the certificate of the server. Whether that was called back is not asked by itself.
- No `COPY`, no cursors, no statements that are prepared once and used often, and no way to send many questions at once. Only `BEGIN` and the first question go together.
- There is no way to stop a question that takes long: the connection is closed, and the server may still go on. The pool then makes a new one, so on the server there can be more than its `most`. `statement_timeout` in the `settings` of the pool helps against that. An answer comes as a whole and is kept in memory, with at most 16 MB if the program does not say another number.
- A connection of the pool that breaks just when it is used again makes a `poolQuery` `lost`, though the server may never have got it. Connections that nobody uses stay open, each with a task of its own that waits. So to take a connection costs two messages between tasks. Who waits for one gets it from whoever gives it back. With 64 clients and 10 connections a server on one core answered 12,800 times a second with one thread, and 10,500 with four. Before the pool was made of tasks it was 15,400, measured once. There is one pool for each program, and one more over TLS.
- What is said with `NOTIFY` while a connection that listens is broken is lost, as PostgreSQL does not keep it. Nothing connects again by itself: the program must do so, and then read anew what it has in memory. A `query` of `sql!"listen ..."` listens too, but what comes is thrown away.
- A plan (`postgres.Db`) that was in the way of another one is not run again by itself. That it asks the server as it says was tried, not proved.
- `sql!` keeps values out of the SQL text, and looks at quotation marks and comments, but does not know SQL. It takes for granted that `standard_conforming_strings` is on, as it is unless somebody changed it. `Sql.unchecked` goes around all of it. What a question may do is for the rights of its user in the database to say.
- Whether the SQL text is right, and fits the tables and the values, only the server says, when the program runs.
- Passwords are for `scram-sha-256` and in ASCII. A server that wants the password itself gets none, also over TLS, and there is no OAuth and no GSSAPI.
- `uuid`, ranges and rows within rows are read and written as texts. Arrays of `box` are not read, as they have a `;` between their elements. That a list or a `Float` is read as it was written was tried, not proved.
- It was not tried through PgBouncer. By what its manual says it refuses us, since we set `bytea_output` at the beginning, unless that is in its `ignore_startup_parameters`.
- One server for each pool: there is no list of servers to try, and none to find the one that can be written to. There is no reading of `postgresql://` addresses, `.pgpass` or the other variables of `libpq`. A program that is to take a database with TLS or without, as the settings say, has to call `postgresSettings` or `postgresTlsSettings` itself, and has its parts twice (`tsu use`).
- What the server only warns of (`NOTICE`, `WARNING`) is thrown away.
- If a moment is written to a `timestamp`, or a time without a zone to a `timestamptz`, nobody notices. It is then taken as UTC. Of dates only the years 1 to 9999 are read.
- The parts for SHA-256 and SCRAM are our own. They were compared with OpenSSL, but nobody else has looked at them.

## Asking other servers (`httpClient.ask`, `httpsClient.ask`)

- Each request has a connection of its own, so each pays for the agreement anew. Nothing asks again by itself, not even what was not sent.
- Requests and answers are in memory as a whole. There is no way to send or take one in pieces, no HTTP/2, no proxy, and what is packed (gzip) is not asked for and not unpacked.
- An answer that comes before all of a long body has gone out is not read. If the server closes then, it is `failed`, and its status is lost.
- We cannot show a certificate of our own (mTLS).
- Without TLS, an answer that does not say how long it is may have been cut off, and nobody notices.
- Both were tried with servers that are made in `tests/ask.py`, and not yet with a real API.

## Login with Entra ID

- The real Entra ID was asked only without a client of ours, and it answered as expected (an error). All else was tried with one that is made in `tests/entra.py`. With a real tenant, only one successful login with `spa` was tried, on 2026-12-28. **The "Web" way was not tried with a real tenant.**
- Only Microsoft Entra ID, with one tenant. A "Web" application needs a client secret, not a certificate. A "Single-page application" (`spa`) has neither.
- The signature of the ID token is not looked at. That is allowed since we fetch the token ourselves over TLS, so all rests on the certificate of the server. A token that comes with a request to an API cannot be checked here.
- With `spa`, the token comes through the browser, and its signature is checked. The RS256 check is our own (`oidc/TsunagiOidc/Signature.lean`): it was tried against signatures of OpenSSL, nothing is proved of it, and nobody else has looked at it.
- With `spa`, the keys of Entra ID are fetched at every login and not kept. Somebody who begins logins and sends rubbish makes the program ask Entra ID each time.
- With `spa`, if the browser cannot fetch the token, only the page says why, and nothing is in the log.
- The lists of certificates that were called back come over HTTP on port 80. If there is none from before and none can be had, nobody can log in.
- A session is a signed cookie. Nothing here ends one before its time: who has copied the cookie can use it until then, also after a logout. A program that asks a table at each request, as `programs/Staff/Main.lean` does, can shut a person out, but not one browser. That Entra ID has shut somebody out is seen at the next login.
- What is in the cookies is signed and not hidden: the user can read their object ID, name and account there.
- A browser can go through only one login at a time. If somebody opens two pages at once without being logged in, only the login that was begun last works, and the other one shows a page that says to try again.
- There are no groups, no roles and no access tokens for other services, such as Microsoft Graph.

## gRPC

- It was tried with grpc-go 1.86 and with itself, on one computer. Not with gRPC in other languages, not over a real network, and not behind a balancer such as ELB. How fast it is was not measured.
- Nothing is packed. A message that is packed is refused with `UNIMPLEMENTED`, and we tell the other side only by that. Clients pack only if somebody tells them to.
- Clients cannot be asked for a certificate, and ours cannot show one (mTLS).
- All calls of a program share one connection to one server, and there is one address at a time: calls are not spread over several servers, unless a balancer does so for each call. A server that takes 100 calls at once makes the others wait. There is one server for each copy of the library.
- A call fails at once if the server cannot be reached. There is no way to say that it should wait, no policy for asking again, and the wait between two tries is without chance in it, so many clients may come back at the same moment.
- That a computer has vanished without a word is seen after two minutes (keepalive of TCP), or when the time of a call is over. No PING of HTTP/2 is sent, but one is answered.
- What waits to be sent, and what came and was not taken yet, is in memory: for a call that is not much more than one message and 64 or 256 KB, and with 100 calls for each connection that can be much. The number of connections is limited by `door.next`, all together by `limitMemory` alone.
- One task has a call. To send and to receive at the same time for the same call, for example in a chat, is not possible: a part waits for the one or the other.
- The program does not hear by itself that a client has gone, only when it uses the call or waits with `grpc.pause`. When the time is over, nothing is stopped.
- `.proto`: only proto3, without editions and extensions. Fields that are not known are lost. There is no JSON for messages, and no reflection (`grpcurl` needs the `.proto` file). A text that is not UTF-8 makes a message unreadable.

## RabbitMQ

- `stay` connects again until somebody says `leave`. That it goes on whatever RabbitMQ says once it was connected, and never waits longer than 30 seconds between two tries, is proved of the calculation behind it. That it does so was tried, with a RabbitMQ that was killed while programs sent and received, but not proved.
- `accepted` means that RabbitMQ has the message, not that anybody will get it: if no queue is bound to the exchange, RabbitMQ throws it away and says yes. One cannot ask to hear of that (`mandatory`).
- A message is there at least once, and may come twice. Nothing here finds that out: the program has to look for `message.id` itself, or takes `rmqPostgres`. That each message gets its `ack`, `nack` or `reject` just once is checked when the program is built, but not whether `ack` was said too early.
- Only quorum queues are made. Queues of another kind can be used with `make := false`, and nothing looks whether they are on the disk. There are no streams, no AMQP 1.0, and one cannot ask for single messages (`basic.get`). A queue that was made in another way is never changed.
- If a message is worked on for longer than RabbitMQ allows (30 minutes), the whole connection ends, not only that queue.
- While a server is just being reached, `leave` only counts after that, which can take 20 seconds.
- What the program has not sent yet is lost if the program ends. Whoever cannot have that takes `rmqPostgres`, see below. Messages have no time after which they expire and no priority, and there are no transactions of AMQP.
- That an answer is only taken for the messages that it names is proved, and so is that frames are read as they were written. It is also proved that nothing is said about a message of an earlier connection. That what RabbitMQ has accepted is still there after it was killed was tried, on one computer, and so was that nothing is lost if whoever receives is killed again and again.
- It was tried with RabbitMQ 4.4.2, and receiving also with 4.2, on one computer, in the clear and over TLS. Sending and receiving also with three servers as one cluster on this computer, of which one at a time was killed. Not with a cluster that falls apart into two halves, not over a real network, and not with that of a provider.
- The only way to say who we are is a user with a password (`PLAIN`). There are no certificates of clients and no OAuth.
- Without TLS it goes to this computer only, so also not from one container to another.
- Whether the certificate of the server was called back is not asked.

## RabbitMQ and PostgreSQL together (`rmqPostgres`)

- **What a message brings about counts once only inside of the database.** An e-mail that is sent, or a request to another server, may still be done twice.
- It knows a message by its `id` and its queue. If whoever sends gives the same `id` to two different messages, the second one is thrown away. After `forget`, one that comes again counts as new.
- The order is not kept, neither of what comes nor of what goes.
- What waits to be sent has at most 4 MiB for each message. If RabbitMQ never accepts one, it stays in the table for ever, and is tried every five minutes.
- That nothing of the work is asked of the database if it says that the message was here before is proved. That it says so, and all that has to do with what is killed when, was tried, not proved: with 3000 orders, while the program, PostgreSQL and RabbitMQ were killed. Not tried with servers over TLS, only built.

## Redis

- Only notifications: `PUBLISH`, and to hear channels and patterns. There are no keys and values, no locks, no streams, no `SPUBLISH`, no Sentinel, and one cannot send other commands.
- Whoever does not listen when something is published never gets it. `missed` says that this may have happened, but not whether, and not what. That nothing which has come is thrown away in silence is proved. That whoever listens hears `missed` whenever something was lost on the way was tried, not proved: while 5000 messages were published, the connection was cut and the server killed.
- **`sent` does not mean that anybody has heard it.** If the server has just become a replica, up to `heartbeat` seconds of what is published may reach only those who are connected to that one. They, and all others who stay connected, are not told.
- What waits to be published is gone if the program ends.
- That nobody gives up after having been connected once, and that no pause is longer than 30 seconds, is proved of the calculation behind it. That an answer goes to whoever has waited longest is proved too. That what is written can be read again was tried only.
- It was tried with Redis 7.0 and 8.12 and Valkey 9.2, on one computer, in the clear and over TLS, also with a primary that became a replica, one that stood still, and a cluster of two. Not with older ones, not over a real network, and not with that of a provider, such as ElastiCache.
- The only way to say who we are is a user with a password. There are no certificates of clients, and no login with IAM.
- Without TLS it goes to this computer only, so also not from one container to another. Whether the certificate of the server was called back is not asked.
- While a server is just being reached, `leave` only counts after that, which can take 20 seconds.

## PDF

- It only makes new files. It does not read, change, join or sign any, and has no forms, no passwords and no PDF/A.
- Nothing is proved. `tests/pdf.py` reads the files again, and so do poppler and Ghostscript if they are there. **It was not tried in Acrobat, in browsers or on a printer.** Of real fonts, IPAex Gothic and Mincho, DejaVu Sans and Droid Sans Fallback were tried.
- Fonts must have TrueType outlines. CFF (most `.otf`, Noto CJK) is refused, and so are fonts for the web (`.woff`).
- One character is one glyph. So there is no kerning, there are no ligatures, no variants of a character (such as 葛 with a selector behind it: that is an error), and nothing for Arabic, Hebrew or the languages of India. There is no text from top to bottom.
- There is no other font to turn to if one does not have a character: a text is in one font.
- Pictures are JPEG only. There is no PNG and nothing that one can see through, so a seal over a text hides it. That a camera notes how a picture is to be turned is not looked at.
- Tables: columns have the width that one says, cells cannot be joined, and there are no sums for each page. Between a table and what comes after it a page may end.
- A font is believed to be one that the program chose. A broken one stops nothing (300 were tried), but one that was made for it could take much memory. So do not take fonts from strangers.
- The whole file is in memory.

## TLS

- It takes the OpenSSL of the computer, `libssl.so.4` or `libssl.so.3`. Programs with `Tsunagi.TlsInside` have the one of Lean inside, and are mended only by a new build with a newer Lean. Who can set `LD_LIBRARY_PATH` can have another one loaded, as everywhere.
- `tls.agree` does not ask whether a certificate was called back. `revocation.check` does, with the lists (CRL) but not with OCSP. A list is kept for an hour, so what was called back within that hour is not seen, and longer if no new list can be had. Lists are in memory only: after a new start they are fetched again. Many that ask at the same moment for a list that is not there fetch it several times. Each look reads the whole list, in the thread of the task: about 10 ms for 1 MB.
- A server is not told that its certificate will soon end, and does not get new ones by itself. Clients cannot be asked for a certificate.
- The key stays in the memory of the program. Whether others can read its file is not looked at.

## The calendar (`programs/Calendar/Main.lean`)

- Whoever has the address of a calendar can read and change it, and it cannot be taken back or changed. There are no accounts: names are what people say. Anybody who reaches the server can make calendars, up to 1000, and none can be thrown away in the browser.
- Times are those of a clock on the wall, without a time zone. An event that repeats can only be changed as a whole.
- Several `Calendar/Postgres.lean` on the same tables hear of each other's changes at once, but each shows only its own visitors as here. For each change the others read the whole calendar again, which is slow if it is large. Who changes the tables by hand must raise `seq` in `calendar`; it is then seen after the next change through a program, or when the connection that listens is made anew.
- Somebody whose computer vanishes without a word is still shown as here for a while: see `orRead` in the middle of an answer above. A tab that nobody looks at stops to listen after a minute, and gets everything when it is looked at again.
- The log has no path, no key and nothing that people wrote, but a sign for each calendar (`Calendar/Log.lean`) and the address of each client. Whoever has a key can find out what was done with its calendar. Behind a proxy the address is that of the proxy. A client that goes without a request, or is silent for too long, is not in the log.
- The script for the browser is plain JavaScript, and nothing here checks it. It was tried in Chrome alone.
