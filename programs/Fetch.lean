module
public import Tsunagi
public import Tsunagi.Tls
public import TsunagiHttp.Revocation
/-! `fetch https://HOST[:PORT]/PATH [ADDRESS:PORT]` writes a page to its output. An IPv6 address stands in brackets:
`[::1]:443`. The other side must have a certificate for HOST,
also if an ADDRESS is given, which is then taken instead of asking DNS. It must not have been called back either,
and if that cannot be found out, there is no page. Who counts as trustworthy is in the file that the variable
`SSL_CERT_FILE` names, or in that of this computer. Its status is 0 if all of a good page has come, 1 for another answer of the
server, 2 if it was not asked properly, 3 if it did not work, and 4 if the page was cut off.
`fetch --version` says which OpenSSL does the secrets. -/

public section
open Tsunagi

def readUrl (url : String) : Option (String × Nat × String) := do
  -- A space or a new line in it could end the line of the request, and begin something else.
  guard (url.startsWith "https://" && httpClient.plain url && url.utf8ByteSize < 8000)
  let rest := (url.drop 8).toString
  let host := (rest.takeWhile fun c => c != '/' && c != '?').toString
  let path := (rest.drop host.length).toString
  -- An IPv6 address stands in brackets: `https://[2001:db8::1]:8443/`.
  let (name, port) ← if host.startsWith "[" then match (host.drop 1).toString.splitOn "]" with
      | [name, port] => if name.contains ':' && (Linux.Ip.read name).isSome then some (name, port) else none
      | _ => none
    else let name := (host.takeWhile (· != ':')).toString; some (name, (host.drop name.length).toString)
  let port ← if port.isEmpty then some 443 else if port.startsWith ":" then Linux.Ip.number (port.drop 1).toString 65536 else none
  guard (Linux.isHost name && port != 0)
  return (name, port, if path.startsWith "/" then path else "/" ++ path)

tsu function asksVersion (arguments : texts, version : text) -> yes (text : text) | no := if arguments == ["--version"] then yes (version ++ "\n") else no
tsu function urlIn (arguments : texts) -> ok (host : text, port : nat, data : bytes, where_ : text) | bad :=
  match (match arguments with | [url] => some (url, "") | [url, a] => some (url, a) | _ => none) with
  | none => bad
  | some (url, a) => match readUrl url with
    | none => bad
    | some (host, port, path) =>
      let host_ := if host.contains ':' then s!"[{host}]" else host
      let name := if port == 443 then host_ else s!"{host_}:{port}"
      ok host port s!"GET {path} HTTP/1.0\r\nHost: {name}\r\nUser-Agent: tsunagi-fetch\r\nAccept: */*\r\nConnection: close\r\n\r\n".toUTF8 a
tsu function given (where_ : text) -> yes | no := if where_ != "" then yes else no
tsu function usualTrust -> ok (text : text) := ok "/etc/ssl/certs/ca-certificates.crt"
tsu function line (text : text) -> ok (text : text) := ok (text ++ "\n")
tsu function ended (left : httpClient.Left) -> all | short := if left.isNone then all else short
tsu function cutOff -> ok (text : text) := ok "the page was cut off"
tsu function calledBack -> ok (text : text) := ok "the certificate was called back by those who gave it out\n"
tsu function noPage -> ok (text : text) := ok "that is no answer of a web server"

/-- Writes the page while it comes. -/
tsu part copyPage (conn : secure, data : bytes, left : httpClient.Left) -> done | failed (text : text) | cut (text : text)
  repeat
    httpClient.pageIn
      | all =>
        tls.close
        write data=data
          | err => reasonText; return failed
        return done
    write data=data
      | err => tls.close; reasonText; return failed
    tls.receiveSome seconds=30
      | got => continue
      | failed => close it=conn; reasonText; return failed
      | cut => close it=conn; cutOff; return cut
      | eof =>
        tls.close
        ended
          | all => return done
          | short => cutOff; return cut

/-- A connection to the address that was given, or else to one of the host. -/
tsu part reach (host : text, port : nat, where_ : text) -> ok (conn : connection) | failed (text : text)
  given
    | yes =>
      address text=where_
        | bad => line text="that is no address"; return failed
      net.connectTo seconds=10
        | failed => reasonText; line; return failed
      return ok
  dns.server
    | bad => line text="DNS_SERVER must be like 127.0.0.53:53"; return failed
  dns.connectTo seconds=10
    | failed => return failed
  return ok

tsu main (outside : outside)
  arguments
    | err => exit status=2
  tls.library
    | missing => print text="there is no OpenSSL here (libssl.so.4 or libssl.so.3)\n"; exit status=2
  asksVersion
    | yes => print; exit status=0
  urlIn
    | bad => print text="fetch https://HOST[:PORT]/PATH [ADDRESS:PORT]\n"; exit status=2
  environment name="SSL_CERT_FILE"
    | missing => usualTrust
  placeOf
    | bad => print text="SSL_CERT_FILE is no file\n"; exit status=2
  loadFile data=trusted
    | missing | err => print text="nobody to trust: the file with the certificates cannot be read\n"; exit status=2
  trustIn data=trusted
    | bad => print text="nobody to trust: that is no file with certificates\n"; exit status=2
  reach
    | failed => print; exit status=3
  tls.agree seconds=10
    | failed => reasonText; line; print; exit status=3
  dns.server
    | bad => tls.close; print text="DNS_SERVER must be like 127.0.0.53:53\n"; exit status=3
  -- Before anything is said to the other side.
  revocation.check seconds=20
    | revoked => close it=conn; calledBack; print; exit status=3
    | unknown => tls.close; reasonText; line; print; exit status=3
  tls.sendAll seconds=30
    | failed => close it=conn; reasonText; line; print; exit status=3
  httpClient.nothing
  repeat
    tls.receiveSome seconds=30
      | eof => tls.close; noPage; line; print; exit status=3
      | cut => close it=conn; cutOff; line; print; exit status=4
      | failed => close it=conn; reasonText; line; print; exit status=3
    httpClient.headIn
      | more => continue
      | bad => tls.close; noPage; line; print; exit status=3
      | good =>
        copyPage
          | done => exit status=0
          | failed => line; print; exit status=3
          | cut => line; print; exit status=4
      | other =>
        copyPage
          | done => exit status=1
          | failed => line; print; exit status=3
          | cut => line; print; exit status=4
