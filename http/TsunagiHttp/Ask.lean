module
public import TsunagiHttp.Revocation
public import TsunagiHttp.AskPlain
/-! `httpClient.ask` once more, over TLS: for who asks another server anywhere. What is asked and how an answer is read is in `AskPlain.lean`. -/

@[expose] public section
/-! The same types, so what makes a request or reads an answer is good for both. -/
namespace Tsunagi.httpsClient
export httpClient (Request Reply)
end Tsunagi.httpsClient
namespace Tsunagi.httpsClient.Request
export httpClient.Request (json form)
end Tsunagi.httpsClient.Request

namespace Tsunagi.httpsClient

tsu function written (request : Request) -> ok (host : text, port : nat, data : bytes) | bad (text : text) :=
  match request.bytes "https" 443 with | .ok (host, port, data) => ok host port data | .error why => bad s!"this cannot be asked: {why}"
tsu function calledBack -> ok (text : text) := ok "the certificate was called back"
tsu function notKnown (why : reason) -> ok (text : text) := ok s!"nobody knows whether the certificate was called back: {why.text}"

/-- a whole answer, of at most `most` bytes. The other side has `seconds` for all of it -/
tsu part receiveReply (conn : secure, request : Request, most : nat, seconds : nat) -> got (reply : Reply) | failed (text : text)
  httpClient.unread
  after
  repeat
    receive most=65536
      | eof =>
        tls.close
        httpClient.atEnd
          | bad => httpClient.cutOff; return failed
        return got
      | cut => close it=conn; httpClient.cutOff; return failed
      | err => close it=conn; reasonText; return failed
      | again =>
        waitRead
          | timeout => tls.close; httpClient.late; return failed
          | err => close it=conn; reasonText; return failed
        continue
    httpClient.take
      | bad => tls.close; httpClient.noAnswer; return failed
      | whole => tls.close; return got
    isOver
      | yes => tls.close; httpClient.late; return failed

/-- asks another server, and gives its answer whatever its status is, with a body of at most `most` bytes. An answer that names another place is given like any other: its `location` is not followed.

The other side must have a certificate for the host from somebody in `trust`, and it must not have been called back: if that cannot be found out, nothing is sent (see `revocation.check`; the lists come over HTTP, so port 80 must be open to the outside).

`notAsked`: nothing of the request was sent, so to ask again does no harm. `failed`: **nobody knows whether the other side has done what was asked**. Both have a line for people. `seconds` is for each step -/
tsu part ask (request : Request, trust : trust, most : nat, seconds : nat) -> got (reply : Reply) | notAsked (text : text) | failed (text : text)
  written data=asked
    | bad => return notAsked
  dns.server
    | bad => httpClient.noServer; return notAsked
  dns.connectTo
    | failed => httpClient.oneLine; return notAsked
  tls.agree
    | failed => reasonText; return notAsked
  revocation.check
    | revoked => close it=conn; calledBack; return notAsked
    | unknown => tls.close; notKnown; return notAsked
  tls.sendAll data=asked
    | failed => close it=conn; reasonText; return failed
  receiveReply
    | failed => return failed
  return got

end Tsunagi.httpsClient
