# HTTP for Tsunagi

HTTP/1.1 for servers, and for who asks them. Clients can stay and ask again, send bodies of any size, also in chunks, and get files, or only what they do not have of them. There is no HTTP/2. `tsunagi` itself knows nothing of HTTP, so another package can do it in another way.

```toml
[[require]]
name = "tsunagi-http"
git = "https://github.com/osiire/tsunagi"
subDir = "http"
rev = "v0.4.0"
```

This brings `tsunagi` along, in the version that belongs to it. `../Tsunagi/README.md` says how to write a program, and begins with a server. It also says how to make [a faster one for what is released](../Tsunagi/README.md#a-faster-program-for-what-is-released), with `lake build Hello:boost`. The speeds below are with the normal build.

| Take | For |
|---|---|
| `public import TsunagiHttp` | `http` |
| `public import TsunagiHttp.Https` | also `https`, the same over TLS, for connections from `tlsServer.agree` |
| `public import TsunagiHttp.Get` | `httpClient.get`: only a page from another server, without TLS. Most often `httpClient.ask` is better |
| `public import TsunagiHttp.AskPlain` | `httpClient.ask`: asks another server without TLS, such as one on this computer, and gives its whole answer |
| `public import TsunagiHttp.Ask` | `httpsClient.ask`: asks another server over TLS, such as an API, and gives its whole answer |
| `public import TsunagiHttp.Metrics` | `httpMetrics`: what clients got, how long it took, and an address where Prometheus gets that |
| `public import TsunagiHttp.Revocation` | `revocation.check`: whether the certificate of the other side was called back |

## Clients that stay

```lean
module
public import Tsunagi
public import TsunagiHttp
public section
open Tsunagi

tsu function route (request : http.Request) -> file (path : path) | other (answer : http.Answer) :=
  match request.method, request.path with
  | "GET", "/hello" => other (.html "<p>hello</p>")
  | _, _ => match (http.fileOf.run request "/").1 with
    | .inl (p, _) => file p
    | .inr _ => other (.text "not found\n" 404)
tsu function notFound -> ok (answer : http.Answer) := ok (.text "not found\n" 404)

tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    route
      | file =>
        http.replyFile cache="no-cache" seconds=10
          | next => continue
          | over => return done
          | missing => notFound
    http.reply seconds=10
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18209
    | failed => print text="the port is in use\n"; exit status=1
  repeat
    door.next most=100
      | over | failed => exit status=1
    guest.spawn
```

The types keep the order. `welcome` makes a `client` of a connection, and `nextRequest` makes it `owing`. Only an answer makes it a `client` again, so none is forgotten, none is given twice, and nobody asks for the next request before. **`over` always means that the connection is closed already**, and that the client was told why if it did something wrong. For a log there is more to know, see below.

| Words | For |
|---|---|
| `http.welcome nextRequest` | the next request, as an `http.Request`. A client may be silent for `idle` seconds after an answer. `http.limitIdle most=32` says how many may be so at a time, see below |
| `http.takeBody` | the body, as a whole |
| `http.takePiece` | the body piece by piece, for what should not be in memory |
| `http.takeForm storeForm` | a form with files, in memory or into a directory: see below |
| `http.reply` | a whole answer, an `http.Answer` |
| `http.replyFile` | a file. A client that has it already gets a 304, and one that asks for a range gets that |
| `http.replyFileAs` | the same with an `answer` that says which headers go with it: see below |
| `http.replyPlace` | the same with a file anywhere, such as one that was uploaded |
| `http.replyStream more last breakOff` | an answer whose length nobody knows at the begin |
| `http.heard` | after `ready` of an `orRead` in the middle of such an answer: notices if the client has gone |
| `http.fileOf` | the file that a request names, with `index.html` for a `/` at the end |

**Clients that stay.** Each holds a place of `door.next` while it says nothing. So no more than `http.limitIdle` allow may do so, 32 if the program does not say it. Whoever comes after that gets `Connection: close` with its answer and has to connect again, which costs time but loses nothing. Take less than `door.next most=` lets in, or silent ones could keep all others out. A client counts from its answer on until it asks again. One that listens to a `replyStream` counts only from its end, so there may be a few more for a while.

**Behind a load balancer** two things are to be set, since it keeps many connections and uses them again:

- `http.limitIdle`: 32 is few there. Take one a little below `most` of `door.next`. `https.limitIdle` is another one.
- `idle`: longer than the balancer keeps a connection that is not used. If the server is the first to close, a request may be on its way just then, and a visitor sees a 502. So if the balancer waits for 60 seconds, take `http.nextRequest idle=75`.

In Lean, a `Request` has `method target host headers`, and `path`, `query`, `header "accept"`, `all "cookie"` and `reads` (GET or HEAD). An `Answer` is made with `.text`, `.html`, `.json` (each with a status, if it is not 200) or `.goTo "/there"`, or as `{ status, type, headers, body }`, and `a.with "Cache-Control" "no-store"` adds a header. The library adds the length, the date and what belongs to the connection, leaves out the body for `HEAD`, and answers with 304 if there is an `ETag` that the client knows.

`replyFileAs` is for a file with more headers, such as a Content-Security-Policy. `http.Answer.ofFile path "no-cache"` is what `replyFile` says itself, with the type by the end of the name, and `with` adds to it:

    tsu function framed (path : path) -> ok (answer : http.Answer) :=
      ok ((http.Answer.ofFile path "no-cache").with "Content-Security-Policy" "default-src 'self'")

    framed
    http.replyFileAs seconds=10

The headers go out with a 200, a 206 and a 304. The answers without a file that the library makes itself (405, 412, 416 and 500) do not have them.

Text, JSON, SVG and the like from `replyFile` go out packed (gzip) to clients that can unpack it, from 1000 bytes on, each time anew. That keeps one thread busy, about 4 ms for 64 KB, and the others go on; `tsu threads 8` says how many there are. For answers and streams the program has to say so, with `a.packed`. **Do not say it for an answer that has a secret in it together with something that others can choose**, such as the words of a search: from its length alone, somebody who can read along could guess the secret, also with TLS (this is known as BREACH).

### The access log

`http` and `https` write it themselves. A program with `tsu logged main` (see `../Tsunagi/README.md`) has it without saying anything about it, and one without a log has none. This is newer than `v0.4.0`, so take `rev = "main"` until there is a tag with it.

    2026-12-29T14:43:12.111Z info  httpLog.asked asked client="127.0.0.1:50312" method="GET" path="/hello"
    2026-12-29T14:43:12.123Z info  httpLog.answered answered client="127.0.0.1:50312" method="GET" path="/hello" status=200 bytes=171 whole=true milliseconds=12
    2026-12-29T14:43:12.395Z info  httpLog.asked asked client="127.0.0.1:50314" method="POST" path="/order"
    2026-12-29T14:43:12.407Z error httpLog.answered answered client="127.0.0.1:50314" method="POST" path="/order" status=503 bytes=162 whole=true milliseconds=12
    2026-12-29T14:43:13.020Z info  httpLog.refused this was no request, or it took too long client="127.0.0.1:50316" status=400

How much there is stands in `.log.conf`, and can change while the program runs:

    # nothing at all
    level httpLog = off
    # or only answers with a status from 500 on
    level httpLog = error
    # or no line for the request, only for its answer
    level httpLog.asked = off

| Line | When |
|---|---|
| `httpLog.asked` | the head of a request is there, and its body perhaps not yet |
| `httpLog.answered` | its answer has ended, also one in pieces, and also if the client did not take all (`whole=false`). **From the status 500 on it is an `error`**, and else `info`. `milliseconds` is the time since `asked` |
| `httpLog.gone` | the client went while its body was still on its way, so it had no answer |
| `httpLog.refused` | what came was no request, or its head was too long or too slow. The client was told `status` |

- A client asks one thing after the other over a connection. So the next `answered` or `gone` with the same `client` belongs to its `asked`.
- **The path is in the log.** What comes after `?`, headers and bodies never are. If a path is a secret in your program, such as a link that lets in whoever knows it, say before anybody can connect what to show in its place. It counts for `http` and `https`:

      tsu function what -> ok (what : httpLog.Show) := ok fun request => [("route", log.shown (routeOf request))]

      what
      httpLog.shows

- Of a path there are at most 1000 characters, and a method that is not a usual one is `other`. What `welcomeAs` was given is in all these lines too. If it has a `client` of its own, that one counts.
- The parts with `readHead` have the same lines, but for `readHead` itself if it is `tooLong` or `late`: then there is only the line of the answer.
- `httpMetrics.keep` has no lines, since Prometheus asks all the time.
- It costs something: 34,200 short answers a second with both lines, and 42,200 in a program without a log, on one efficiency core of an i9-13900KF. That was measured when one thread had all clients, and not again since.

### Lines of your own

A program can also log this itself, for example with what it knows of a request, and then say `level httpLog = off`:

```lean
tsu log answered info "answered" (request : http.Request, sent : http.Sent, milliseconds : nat)
tsu log refused info "this was no request" (context : log.Fields, status : nat)
tsu function known (request : http.Request) -> ok (request : http.Request) :=
  ok { request with context := request.context.and "path" request.path }

tsu part client (conn : connection, context : log.Fields) -> done
  http.welcomeAs
  repeat
    http.nextRequest idle=60 seconds=10
      | over =>
        http.wasRefused
          | yes => refused; return done
          | no => return done
    now
    known
    answerTo
    http.reply seconds=10
      | over => elapsed; answered; return done
    elapsed
    answered
```

    2026-12-27T14:43:12.123Z info  answered answered client="127.0.0.1:50312" path="/hello" status=200 bytes=171 whole=true milliseconds=0

- `welcomeAs` takes a `log.Fields`, such as one with the address of the client. It is in the `context` of each request of this client, and a line that takes a `request` shows what is in there, and nothing else: what a client wrote can be secret. The program adds what may be seen, and that is gone with the next request.
- `reply`, `replyFile` and `last` give `sent`, with `next` and with `over`: the `status` that the client really got (304 if it has the same already), the `bytes` with the head, and `whole`. So `over` with `whole=true` is a normal end. With `whole=false` the client went before it had all, and a piece that was on its way then is not in `bytes`. An answer from `reply` that is not long and packed is one piece. `more`, `replyStream` and `heard` have it where they end the connection, and `breakOff` too.
- `nextRequest` and `takeBody` give a `status` with `over`: what the client was told (400, 408, 413, 431 and so on), or 0 if it has gone or was silent. `http.wasRefused` asks for that.
- With `over`, the connection is closed already, and `elapsed` has the time for that in it. Over TLS that can be ten seconds, if the client reads nothing.

## For Prometheus and Grafana

This is newer than `v0.4.0`, so take `rev = "main"` until there is a tag with it. What counts is in `tsunagi` itself (`Tsunagi.Metrics`), and what has to do with HTTP is here. So a program without a web server, or with `tsunagi-grpc` alone, takes `tsunagi-http` as well to have `httpMetrics.keep`.

```lean
public import Tsunagi.Metrics
public import TsunagiHttp.Metrics

tsu part numbers -> never
  address text="127.0.0.1:9100"
    | bad => exit status=1
  httpMetrics.keep
  reasonText
  print
  exit status=1

tsu main
  numbers.spawn
  ...
  repeat
    http.nextRequest idle=60 seconds=10
      | over => httpMetrics.refused; finish
    now
    route                       -- gives `route`, a word such as "/orders/{id}"
    ...
    http.reply seconds=10
      | over => elapsed; httpMetrics.answered; finish
    elapsed
    httpMetrics.answered
```

- `httpMetrics.keep`, in a task of its own, answers to `GET /metrics` at this address, and to nothing else. It only comes back if it cannot listen there. **Whoever reaches the address can read all numbers**, and it has no TLS, so let only Prometheus get there. It is good for any program, also for one that is no web server or that has `https` or `grpc`. It is there until the program ends, also while `http.drain` waits.
- On that page are processor time, memory and what is open, and all that the program counts itself with `tsu counter`, `tsu gauge` and `tsu histogram`: see `../Tsunagi/README.md`.
- `httpMetrics.answered` takes `route request sent milliseconds` and makes `http_requests_total` (with `method`, `route` and `status`), `http_request_duration_seconds`, `http_response_bytes_total` and, if the client went before it had all, `http_answers_cut_total`. With `https` it is the same.
- **`route` is a word of the program, and not the path**: anybody can ask for any path, and each one would be kept. A function that looks at the path knows which word it is. A method that is not a usual one is `other`.
- `httpMetrics.refused` takes the `status` that `nextRequest` and `takeBody` give with `over`, and makes `http_refused_total`. If the client has just gone, it counts nothing.
- Take `127.0.0.1` if Prometheus runs on the same computer, and otherwise an address of the network inside, or `0.0.0.0` with a firewall before it.
- Where only one port can be had, `httpMetrics.page` gives the numbers as an `answer` for `reply`. Then the program has to see to it who may ask.
- Several processes with `net.listenShared` each need an address of their own for this, and Prometheus must know all of them.
- To count costs a little: 38,200 short answers a second in place of 42,600, on one efficiency core of an i9-13900KF. That was measured when one thread had all clients, and not again since.

The program needs no file for this. If the address is to be another one in each place, take it from the settings (`tsu config`, see `../Tsunagi/README.md`):

    structure Config where
      /-- Where Prometheus gets the numbers. -/
      metrics : Address := ⟨.four 0x7f000001, 9100⟩
    tsu config settings of Config file ".shop.conf" environment "SHOP"
    tsu function metricsAt (config : Config) -> ok (address : address) := ok config.metrics

After `settings.load`, say `metricsAt` before `httpMetrics.keep`. Then `SHOP_METRICS=10.0.0.5:9100` or the line `metrics = 10.0.0.5:9100` in `.shop.conf` changes it.

Prometheus has to know where to ask, in its `prometheus.yml`. With several processes, all of them stand in `targets`:

```yaml
scrape_configs:
  - job_name: shop
    scrape_interval: 5s
    static_configs:
      - targets: ["127.0.0.1:9100"]
```

`../programs/Measured/` has all of it: a small shop, and beside it `compose.yml`, which starts a Prometheus and a Grafana. `grafana/tsunagi.json` there is a page of charts for any program that uses `httpMetrics`: requests, errors, how long they took, processor, memory, connections. In a Grafana of your own, add that Prometheus as a data source and import that file.

    (cd programs && lake build measured && .lake/build/bin/measured) &
    (cd programs/Measured && docker compose up)      # then open http://127.0.0.1:3000/

## Forms and JSON

| In Lean | is |
|---|---|
| `http.formOf body` | the fields of a form, `[("name", "Ann Lee"), ("city", "Köln")]`. `f.lookup "name"` finds one. `none`: this is no form |
| `request.fields` | the same of what comes after `?` |
| `http.fieldText text` | a text for an address, `"/?q=" ++ http.fieldText q`. Whatever is in it, it is read as the same again (`fieldValue_fieldText`) |
| `json.Value` | a value to answer with. Texts, numbers, `true` and `false` are written as they are. It is from `Tsunagi.Data`, so it is there without HTTP too |
| `json.readBytes body` | the `json.Value` that came as a body. `none`: this is no JSON. `json.read text` does the same with a text |
| `http.Html` | a piece of a page. `http.Html.fixed` makes one of what stands in the program, `http.Html.esc` of what people wrote, `++` and `http.Html.all` put them together, and `.raw` is the text for `http.Answer.html`. What went through `esc` can neither begin a tag nor end a quoted value (`esc_safe`) |

    tsu function found (body : bytes) -> ok (answer : http.Answer) | bad :=
      match (http.formOf body).bind (·.lookup "name") with
      | some name => ok (json.Value.answer (.object [("name", name), ("age", 7), ("tags", .list ["a", "b"])]))
      | none => bad

`j.answer 404` has another status, `j.event "news"` is an event for browsers that listen (see below), and `j.line` is the text. What people wrote cannot end the text that it stands in, nor begin a tag or a line (`json.quotedChars_safe`).

What came is taken apart with `field`, `asText`, `asInt`, `asBool` and `asList`. Each gives `none` if it is something else:

    tsu function told (body : bytes) -> ok (answer : http.Answer) | bad :=
      match (json.readBytes body).bind fun j => return (← (← j.field "name").asText, ← (← j.field "age").asInt) with
      | some (name, age) => ok (http.Answer.text s!"{name} is {age}\n")
      | none => bad

For a type of your own `tsu json` makes both directions, and the type for TypeScript: see [there](../Tsunagi/README.md#types-of-your-own-in-json-tsu-json).

Whatever `line` writes is read as the same again (`json.read_line`), as long as it keeps to the limits: at most 500 lists and objects within each other, and numbers of at most 1000 characters. The rest is `none`, and so is half a character (`"\ud800"`). If a name is there twice, both are kept, and `field` finds the first, where a browser takes the last. A number with a point or an exponent is `.decimal digits exponent`, so `1.5` is `.decimal 15 (-1)`: nothing is rounded, but it is written as `15e-1`, and `asInt` does not take `1.0`. `asDecimal` takes every number, exactly, as a `Decimal`. How long the body may be is for the program to say when it reads it.

## Files that people send, and get

```html
<form method="post" action="/put" enctype="multipart/form-data">
  <input name="title"> <input type="file" name="file" multiple> <button>Send</button>
</form>
```

    http.storeForm most=100000000 seconds=600
      | over => return over
      | failed => noRoom; return done
    keepInTable

`storeForm` writes the files into `directory`, a `place`, while they come, so they can be larger than the memory. It gives an `http.Form` with `fields` and `files`. `form.field "title"` is a text, and `form.file "file"` the first file of that field, an `http.Upload`:

| | |
|---|---|
| `stored` | what it is called in the directory: 32 digits that nobody can guess. Keep it, for example in a table |
| `name type` | what the browser says of it. That can be anything, so it is only for people to read, and for `download` |
| `size field` | its bytes, and the field that it came in |

- `got`: the disk has all of them. In all other cases none is left. If the program then does not want them, `http.dropForm` removes them.
- Only the user of the program can read them. Take a directory that is not served, and make it before (`makeDirectory`).
- `most` is for the whole body, and `seconds` too: 100 MB over a slow connection take minutes. There can be 1000 parts, and 1 MB of fields.
- `http.takeForm most=5000000 seconds=60` does the same in memory, with the bytes in `body`, for files that go into a database, for example. Both also take forms without files, whichever way the browser sends them.
- Forms come from other sites too: ask `request.foreign` first, as below.
- What is in a file nobody has looked at. That a browser says `image/png` does not make it a picture.

To give one out, the program finds `stored` in its table, sees whether this user may have it, and then:

    tsu function saved (row : Row) -> ok (answer : http.Answer, name : text) := ok (.download row.name row.type) row.stored

    http.stored
      | bad => notFound; return done
    http.replyPlace seconds=60
      | over => return over
      | missing => notFound; return done

- `http.stored` makes the `place` of a name in the `directory`. No name can lead out of it.
- **`Answer.download name type`: the browser saves it and does not open it**, so a page that somebody has uploaded can do nothing on our site. The name can have any letters.
- `Answer.shown name type` lets the browser show it, if that is safe whoever has sent it: pictures, PDF, plain text, sound and films. HTML and SVG are saved all the same.
- A download that was broken off goes on where it was, and a browser that has the file already gets a 304. `seconds` is for each piece that the client takes.
- Only the browser of this user may keep it. A third argument says something else for `Cache-Control`.
- What was just made is an answer like any other: `{ http.Answer.download "list.csv" "text/csv; charset=utf-8" with body := ... }` for `reply`, or for `replyStream` if it is long.

`../programs/Shelf/Main.lean` has all of this.

## Cookies

`request.cookie "name"` is the value of a cookie, and `answer.setCookie "name" "any text" seconds` gives the browser one. It is `HttpOnly`, `SameSite=Lax` and `Secure`; for `http://localhost` add `(safe := false)`. `answer.dropCookie "name"` takes it away. The browser can change what is in it, so sign what you must be able to believe. `tsunagi-oidc` does that for logins.

## Forms on other sites

Any site can make a browser send us a form, and the browser adds our cookies to it (CSRF). `request.foreign` says whether that has happened, from what the browser tells (`Sec-Fetch-Site`, or else `Origin`). **Ask it first in the function that looks at the path**, and answer with 403. Then no form needs a secret number in it:

    tsu function route (request : http.Request) -> foreign | save | start :=
      if request.foreign then foreign else ...

- `GET` and `HEAD` are never `foreign`. So change nothing at one of them.
- A program that is reached over TLS alone says so, `request.foreign "https://"`. Then a page that came without TLS is another site, also for browsers that only send `Origin`.
- A proxy must pass on the `Host` that the browser wrote. If it does not, browsers that only send `Origin` are refused.
- What comes with neither header passes, such as `curl`: it has no cookies of a user. A browser that is so old is not protected by this.

## To end well

When a program is replaced by a new one, nobody should lose an answer:

    tsu part ending -> never
      http.untilStopped
        | failed => exit status=1
      http.drain seconds=8
        | late => exit status=1
      exit status=0

    tsu part guest (conn : connection, seat : door.seat) -> ok
      app.client
      door.leave
      return ok

    tsu main
      ending.spawn
      ...
      repeat
        door.next most=100
          | over => door.rest
          | failed => exit status=1
        guest.spawn

- `http.untilStopped` waits for SIGTERM or Ctrl-C.
- `http.drain` closes the door, so nobody new comes in. A `seat` that is not given back is an error when the program is built.
- `http.drain` lets those go who have no request, and makes `httpEnd.ending` true, which browsers that listen must hear of: see below. All others get their answer. Who has connected and asked nothing yet has one more second.
- `late` comes after `seconds`, with how many `tasks` are still there. Docker kills ten seconds after SIGTERM, if nobody has told it otherwise, and systemd after 90. So take less.
- With `http` and `https` in one program, `http.drain` is for both.
- `main` must not `finish` at `over`: the program would be over at once, with all who wait for an answer. `door.rest` waits until `ending` has ended it.
- A program with a log ends with `log.exit`, in `ending`, as in `../programs/Staff/Main.lean`.
- Who connects in the moment in which the door closes can be cut off. Only a balancer that sends nobody any more before it stops the program can prevent that.

`../programs/Staff/Main.lean` does this, and so do the memos and the calendars.

## More than one process

A server uses as many cores as it has threads: four, or as many as `tsu threads 8` says. That needs nothing else. But the threads wait for each other where they take a task or use a cell, so several processes that share nothing do more on the same cores. Behind a balancer each has a port or a container of its own. On one computer they can also have the same port, if they listen with `net.listenShared`:

    address text="0.0.0.0:80"
      | bad => exit status=1
    net.listenShared
      | failed => exit status=1

Linux then gives each new connection to one of them, and it stays there. They must run as the same user. Nobody starts them or watches over them but you, for example systemd. They know nothing of each other:

- A cell is in one process only. What all should know belongs into a database. A program that keeps its data in memory and in a file of its own, such as `../programs/Memo/Main.lean`, must run once.
- Each has a pool of its own, so PostgreSQL sees `most` connections for each process. Take less.
- Each has threads of its own. With `tsu threads 1` a request takes less of a core, but a long calculation holds up all others in that process.
- What `tsu schedule` does, each of them does. So give it to a program of its own.
- Linux looks at the addresses and not at who has much to do. With few connections, one process may have most of them.
- When one ends, a connection that Linux has given to it and that it has not taken yet is broken off. `http.drain` cannot help there.
- If you start it twice by mistake, nothing says that the port is taken. So do not take `net.listenShared` where the program must run once.

## What it does without being asked

- It refuses what two servers could read in two ways, since a request could be hidden in it: two lengths, a length and chunks, a space before the colon, folded lines, lines that end without CR, two `Host`. It is more strict there than nginx.
- A head may have 16 KB and 100 headers, and a target 8 KB.
- It says `100 Continue` when the program asks for the body, and not before. So a body that is too long is not even sent.
- If the program does not read a body, it is skipped if it is there already. Else the connection ends after the answer, and nothing of the body is taken for a request.
- No header can add another one, whatever is in its value (`headLines_plain`), and a range is always inside of the file (`rangeOf_inside`). Both are proved. The rest of the reading is not proved but tested: `tests/web.py`.

`../programs/Web/Main.lean` shows all of it, and `../programs/Memo/App.lean` is a larger one, also over TLS.

## Browsers that listen

`EventSource` in a browser asks once, and then hears whatever is new (server-sent events). That is an answer in pieces with the type `text/event-stream`, and `http.event text` in Lean makes one event of a text:

    http.replyStream seconds=5
      | over => return over
    repeat
      after seconds=15
      news.orRead
        | over | err => http.breakOff; return over
        | ready =>
          http.heard
            | over => return over
          continue
        | late => quiet
      http.more seconds=5
        | tooMuch => http.breakOff; return over
        | failed => return over

`news` is a `tsu updateWhenBy` of the program, which waits until its cells have something new. Nobody has to wake it:

    tsu updateWhenBy news (seen : nat) -> some (data : bytes, seen : nat) | over reads said, httpEnd.ending :=
      if ending then over else if seen ≥ said.count then wait else ...

- **Read `httpEnd.ending` in it too**, and let the browser go then. Otherwise `http.drain` waits for it until its time is over. A browser with an `EventSource` connects again by itself. It is one cell for `http` and `https`.
- `ready` says that something came from the browser. `http.heard` looks: it is `over` if the browser has gone, which is noticed at once, and then its seat is free again. Otherwise go on and wait again. What the browser asks for early, in the middle of an answer, is kept for `nextRequest`, up to 16 KB. What is left of the body of its request is thrown away.
- `quiet` gives `http.quietEvent`, which means nothing. It is for computers that vanish without a word, since only what is sent shows that. With `id`, a browser that was cut off says in `Last-Event-ID` what it has heard last. `../programs/Web/Main.lean` has all of it. Each browser holds one of the seats of `door`, so allow enough of them.

## One request for each connection

This is less to write. The connection is closed after the answer, and the request comes as `bytes`. Little is checked, so take the other one for all that is not small.

| Words | For |
|---|---|
| `http.readHead readBody` | a request. The connection is `owing` from then on |
| `http.answer refuse answerWith sendFile` | a whole answer |
| `http.begin more end` | an answer in pieces, never longer than its head said |
| `http.relay` | the answer of a server behind |
| `http.pathIn decodedPathIn typeOf` | which file a request names, and its type |
| `http.respond head` | the bytes of an answer |

These answers also work after `nextRequest`, and close the connection then. `../programs/Files/Main.lean` is a small example.

In Lean there are `http.decode` (`%2F` and the like), `http.safe` (what a `path` must be) and `http.plainHeader` (makes a text fit for a header). `tsu help http.reply` shows a type.

## To ask another server

```lean
public import TsunagiHttp.Ask

tsu function newIssue (title : text, token : text) -> ok (request : httpsClient.Request) :=
  ok ((httpsClient.Request.json "https://api.example.com/v1/issues" (.object [("title", title)])).bearer token)
tsu function numberIn (reply : httpsClient.Reply) -> ok (number : nat) | refused (status : nat) :=
  match reply.good, (reply.json.bind (·.field "number")).bind (·.asInt) with
  | true, some n => ok n.toNat
  | _, _ => refused reply.status

  newIssue
  httpsClient.ask most=1000000 seconds=10
    | notAsked => ...
    | failed => ...
  numberIn
```

- Without TLS it is `httpClient.ask`, from `TsunagiHttp.AskPlain`. It takes no `trust`, and all else is the same, also the types: `httpClient.Request` and `httpsClient.Request` are one. **Anybody on the way can read and change what goes over it**, also a token, so it is for this computer and for networks that you trust. Each of the two takes only its own kind of address, `http://` or `https://`: with the other kind it is `notAsked`.
- `httpsClient.ask` needs a `trust`: make it once at the beginning, with `trustIn` and the file of this computer, `/etc/ssl/certs/ca-certificates.crt`. The certificate must be good, and it must be known that it was not called back.
- A `Request` is `{ url := "https://..." }` (or `http://`), with a `method` (`GET` if nothing is said), `headers` and a `body`. `.json url value`, `.form url fields`, `r.with name value` and `r.bearer token` make the usual ones; `.json url value "PUT"` has another method.
- What comes from outside goes into an address only through `http.fieldText`, or `http.fieldsText [("q", q)]` for all that stands after the `?`. A header with the end of a line in it, or with letters outside of ASCII, is not sent: then it is `notAsked`, and the text does not show the value.
- A `Reply` has `status`, `headers` (names in small letters) and `body`, and also `good` (the status begins with 2), `header "location"` and `json`. An answer with a bad status is `got` too. One that names another place is not followed.
- `notAsked`: nothing was sent, so the program can ask again. `failed`: something was sent and no whole answer came, so **nobody knows whether it was done**. Ask again only for what may be done twice, or with a key that the other side knows it by. Nothing asks again by itself. Both have a `text` for people.
- `seconds` is for each step: to connect, to agree, for each list, to send, and for all of the answer.
- If an answer does not say how long it is, it ends with the connection. Over TLS one that was cut off there is `failed`. Without TLS nobody can tell, and it is `got`.
- Each request has a connection of its own.

## Was the certificate called back?

`tls.agree` looks at the name, the time and who has signed. That a certificate was called back since, for example because its key was stolen, it cannot know. So whoever connects goes on with this, before anything is sent:

    dns.server
    revocation.check seconds=20
      | revoked => close it=conn; exit status=3
      | unknown => tls.close; exit status=3

It fetches the lists that the certificates name (CRL, over HTTP; they are signed), and keeps those that were good, 64 MB at most. After an hour it fetches a list again. If it cannot be had then, or a wrong one comes, the last one still counts until its own time is over, and five minutes later the next one is tried. So nobody notices if those who have the lists are away for a while. But a certificate that is called back may still be good for us for an hour: `revocation.lookAgain seconds=600` makes that shorter, and with 0 each list is fetched each time. `unknown` means that a list cannot be had, is too old or is not signed by the right one. Somebody on the way can bring that about, so it is safer to stop there. A certificate that names no list passes. OCSP is not asked. `httpsClient.ask` does all of this by itself. As the lists are in a cell, `check` is not for parts that are `apart`.
