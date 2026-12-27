module
public import Tsunagi.Tls
public import Tsunagi.Log
/-! The certificate of a server, from the files `.certificate.pem` and `.key.pem` in the directory where it runs, also when they change. `load` once at the beginning, and `renew` in a task of its own. What becomes of a new certificate goes into the log, if the program has one. -/

@[expose] public section

namespace Tsunagi.tlsFiles

tsu function wrongPair -> ok (why : text) := ok ".certificate.pem and .key.pem do not belong together"
tsu function noOpenssl -> ok (why : text) := ok "there is no OpenSSL for HTTPS (libssl.so.4 or libssl.so.3)"

/-- The two files as they were when we last looked. -/
structure Files where
  certificate : ByteArray := .empty
  key : ByteArray := .empty
tsu cell seen : Files := {}
tsu function note (certificate : bytes, key : bytes) -> ok writes seen := ok ⟨certificate, key⟩
tsu function another (certificate : bytes, key : bytes) -> yes | no writes seen :=
  if seen.certificate == certificate && seen.key == key then no seen else yes ⟨certificate, key⟩
tsu log renewed info "there is a new certificate, which is used from now on"
tsu log notRenewed error "the files of the certificate have changed, but do not belong together, so the one from before stays"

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
      | bad => notRenewed; continue
    tlsServer.setIdentity
    renewed

/-- takes the files for `tlsServer`, if there are any. `none`: there is no certificate, so it is for the program to go on without TLS or not. `bad`: they are there, but cannot be used, and `why` says it -/
tsu part load -> tls (version : text) | none | bad (why : text)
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
