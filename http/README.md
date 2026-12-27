# HTTP for Tsunagi

HTTP/1.1 for servers. Clients can stay and ask again, send bodies of any size, also in chunks, and get files, or only what they do not have of them. There is no HTTP/2. `tsunagi` itself knows nothing of HTTP, so another package can do it in another way.

```toml
[[require]]
name = "tsunagi-http"
git = "https://github.com/osiire/tsunagi"
subDir = "http"
rev = "v0.4.0"
```

This brings `tsunagi` along, in the version that belongs to it. `../Tsunagi/README.md` says how to write a program, and begins with a server.

| Take | For |
|---|---|
| `public import TsunagiHttp` | `http` |
| `public import TsunagiHttp.Https` | also `https`, the same over TLS, for connections from `tlsServer.agree` |
| `public import TsunagiHttp.Get` | `httpClient.get`: something small from another server, without TLS |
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

tsu main
  net.listenOn port=18209
    | failed => print text="the port is in use\n"; exit status=1
  serve most=100
    | err => close it=socket; exit status=1
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => finish
    route
      | file =>
        http.replyFile cache="no-cache" seconds=10
          | next => continue
          | over => finish
          | missing => notFound
    http.reply seconds=10
      | over => finish
```

The types keep the order. `welcome` makes a `client` of a connection, and `nextRequest` makes it `owing`. Only an answer makes it a `client` again, so none is forgotten, none is given twice, and nobody asks for the next request before. **`over` always means that the connection is closed already**, and that the client was told why if it did something wrong.

| Words | For |
|---|---|
| `http.welcome nextRequest` | the next request, as an `http.Request`. A client may be silent for `idle` seconds after an answer. `http.limitIdle most=32` says how many may be so at a time: take less than `serve` has places |
| `http.takeBody` | the body, as a whole |
| `http.takePiece` | the body piece by piece, for uploads that should not be in memory |
| `http.reply` | a whole answer, an `http.Answer` |
| `http.replyFile` | a file. A client that has it already gets a 304, and one that asks for a range gets that |
| `http.replyStream more last breakOff` | an answer whose length nobody knows at the begin |
| `http.waitTold` | waits in the middle of such an answer for a `tell`, and notices if the client goes |
| `http.fileOf` | the file that a request names, with `index.html` for a `/` at the end |

In Lean, a `Request` has `method target host headers`, and `path`, `query`, `header "accept"`, `all "cookie"` and `reads` (GET or HEAD). An `Answer` is made with `.text`, `.html`, `.json` (each with a status, if it is not 200) or `.goTo "/there"`, or as `{ status, type, headers, body }`, and `a.with "Cache-Control" "no-store"` adds a header. The library adds the length, the date and what belongs to the connection, leaves out the body for `HEAD`, and answers with 304 if there is an `ETag` that the client knows.

Text, JSON, SVG and the like from `replyFile` go out packed (gzip) to clients that can unpack it, from 1000 bytes on, each time anew. Other threads do that (`apart`), so nobody else waits meanwhile; `tsu threads 8` says how many there are. For answers and streams the program has to say so, with `a.packed`. **Do not say it for an answer that has a secret in it together with something that others can choose**, such as the words of a search: from its length alone, somebody who can read along could guess the secret, also with TLS (this is known as BREACH).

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

Whatever `line` writes is read as the same again (`json.read_line`), as long as it keeps to the limits: at most 500 lists and objects within each other, and numbers of at most 1000 characters. The rest is `none`, and so is half a character (`"\ud800"`). If a name is there twice, both are kept, and `field` finds the first, where a browser takes the last. A number with a point or an exponent is `.decimal digits exponent`, so `1.5` is `.decimal 15 (-1)`: nothing is rounded, but it is written as `15e-1`, and `asInt` does not take `1.0`. `asDecimal` takes every number, exactly, as a `Decimal`. How long the body may be is for the program to say when it reads it.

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
      news
        | none =>
          after seconds=15
          http.waitTold key=1
            | told => continue
            | over => return over
            | timeout => quiet
      http.more seconds=5
        | tooMuch => http.breakOff; return over
        | failed => return over

`news` is a function of the program that looks into a cell. Whoever puts something there says `tell key=1`. `http.waitTold` also ends if the browser goes, at once: then it is `over`, and its place in `serve` is free again. `quiet` gives `http.quietEvent`, which means nothing. It is for computers that vanish without a word, since only what is sent shows that. What a client asks for early, in the middle of an answer, is kept for `nextRequest`, up to 16 KB. If the request has a body, take it first (`takeBody`): otherwise it is not noticed that the client goes. With `id`, a browser that was cut off says in `Last-Event-ID` what it has heard last. `../programs/Web/Main.lean` has all of it. Each browser holds one of the places of `serve`, so allow enough of them.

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

## Was the certificate called back?

`tls.agree` looks at the name, the time and who has signed. That a certificate was called back since, for example because its key was stolen, it cannot know. So whoever connects goes on with this, before anything is sent:

    dns.server
      | bad => tls.close; exit status=3
    revocation.check seconds=20
      | revoked => close it=conn; exit status=3
      | unknown => tls.close; exit status=3

It fetches the lists that the certificates name (CRL, over HTTP; they are signed) each time anew, and keeps none. `unknown` means that a list cannot be had, is too old or is not signed by the right one. Somebody on the way can bring that about, so it is safer to stop there. A certificate that names no list passes. OCSP is not asked.
