# HTTP for Tsunagi

What a small web server needs, and no more: it reads one request, answers it, and closes the connection. This is not all of HTTP. There is no keep-alive, no body in chunks, and no HTTP/2, and it does not check all that the standard says of a request. It is for small servers, or for those behind a larger one. `tsunagi` itself knows nothing of HTTP, so another package can do it in another way.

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
| `public import TsunagiHttp.Get` | `httpClient.get`: something small from another server, without TLS |
| `public import TsunagiHttp.Revocation` | `revocation.check`: whether the certificate of the other side was called back |
| `public import TsunagiHttp.Https` | also `https`, the same over TLS, for connections from `tlsServer.agree` |

| Words | For |
|---|---|
| `http.readHead readBody` | a request. The connection is `owing` from then on: only an answer gets rid of it |
| `http.answer refuse answerWith sendFile` | a whole answer |
| `http.begin more end` | an answer in pieces, never longer than its head said |
| `http.relay` | the answer of a server behind |
| `http.pathIn decodedPathIn typeOf` | which file a request names, and its type |
| `http.respond head` | the bytes of an answer |

## Was the certificate called back?

`tls.agree` looks at the name, the time and who has signed. That a certificate was called back since, for example because its key was stolen, it cannot know. So whoever connects goes on with this, before anything is sent:

    dns.server
      | bad => tls.close; exit status=3
    revocation.check seconds=20
      | revoked => close it=conn; exit status=3
      | unknown => tls.close; exit status=3

It fetches the lists that the certificates name (CRL, over HTTP; they are signed) each time anew, and keeps none. `unknown` means that a list cannot be had, is too old or is not signed by the right one. Somebody on the way can bring that about, so it is safer to stop there. A certificate that names no list passes. OCSP is not asked.

In Lean there are `http.decode` (`%2F` and the like), `http.safe` (what a `path` must be) and `http.plainHeader` (makes a text fit for a header). `tsu help http.readHead` shows a type. `../programs/Files.lean` is a small example and `../programs/Memo.lean` a larger one.
