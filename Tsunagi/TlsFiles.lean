module
public import Tsunagi.Tls
/-! The certificate of a server, from the files `.certificate.pem` and `.key.pem` in the directory where it runs, also when they change. `load` once at the beginning, and `renew` in a task of its own. -/

@[expose] public section

/-! Where `renew` says what has become of a new certificate. For another place, such as a log, take `tsu use tlsFiles as NAME with tlsNews as YOURS`: see `programs/Calendar/Log.lean`. -/
namespace Tsunagi.tlsNews
tsu part good (text : text) -> ok
  print
  return ok
tsu part bad (text : text) -> ok
  print
  return ok
end Tsunagi.tlsNews

namespace Tsunagi.tlsFiles

tsu function wrongPair -> ok (text : text) := ok "cannot start: .certificate.pem and .key.pem do not belong together.\n"
tsu function noOpenssl -> ok (text : text) := ok "cannot start: there is no OpenSSL for HTTPS (libssl.so.4 or libssl.so.3).\n"
tsu function securedBy (version : text) -> ok (text : text) := ok s!"secrets by {version}\n"

/-- The two files as they were when we last looked. -/
structure Files where
  certificate : ByteArray := .empty
  key : ByteArray := .empty
tsu cell seen : Files := {}
tsu function note (certificate : bytes, key : bytes) -> ok writes seen := ok ⟨certificate, key⟩
tsu function another (certificate : bytes, key : bytes) -> yes | no writes seen :=
  if seen.certificate == certificate && seen.key == key then no seen else yes ⟨certificate, key⟩
tsu function renewed -> ok (text : text) := ok "There is a new certificate, and it is used from now on.\n"
tsu function notRenewed -> ok (text : text) := ok "The files of the certificate have changed, but do not belong together. The one from before stays.\n"

/-- looks every ten seconds whether there is a new certificate. If its files do not fit together, perhaps since only one of them has been written yet, all stays as it is -/
tsu part renew -> never
  repeat
    after seconds=10
    sleepUntil
    loadFile name=".certificate.pem" data=certificate
      | missing | err => continue
    loadFile name=".key.pem" data=key
      | missing | err => continue
    another
      | no => continue
    identityIn
      | bad => notRenewed; tlsNews.bad; continue
    tlsServer.setIdentity
    renewed
    tlsNews.good

/-- takes the files for `tlsServer`, if there are any. `none`: there is no certificate, so it is for the program to go on without TLS or not. `bad`: they are there, but cannot be used, and `text` is a line that says why -/
tsu part load -> tls (version : text) | none | bad (text : text)
  loadFile name=".certificate.pem" data=certificate
    | missing => return none
    | err => wrongPair; return bad
  loadFile name=".key.pem" data=key
    | missing | err => wrongPair; return bad
  tls.library
    | missing => noOpenssl; return bad
  identityIn
    | bad => wrongPair; return bad
  tlsServer.setIdentity
  note
  return tls

end Tsunagi.tlsFiles
