module
public import Tsunagi.Tls
public import TsunagiHttp.Get
/-! Whether a certificate was called back before its time, for example since somebody has stolen the key. Who gives certificates out keeps
lists of those (CRL). Each certificate says where its list is, and the list is signed: so it may come over HTTP, as it is usual. -/

@[expose] public section
namespace Tsunagi.revocation

/-- One thing in DER at `i`: its kind, and where what is in it begins and ends. -/
def thing (b : ByteArray) (i stop : Nat) : Option (UInt8 × Nat × Nat) := do
  guard (i + 2 ≤ stop && stop ≤ b.size)
  let n := b[i + 1]!.toNat
  if n < 128 then
    guard (i + 2 + n ≤ stop); return (b[i]!, i + 2, i + 2 + n)
  let k := n - 128
  guard (0 < k && k ≤ 4 && i + 2 + k ≤ stop)
  let n := (List.range k).foldl (fun s j => s * 256 + b[i + 2 + j]!.toNat) 0
  guard (i + 2 + k + n ≤ stop); return (b[i]!, i + 2 + k, i + 2 + k + n)

/-- The addresses in CRLDistributionPoints: they lie in lists (0x30) and in the first of what a place can say (0xa0). The names of
others who sign (0xa2) are not for us. -/
def addresses (b : ByteArray) : Nat → Nat → Nat → List String
  | 0, _, _ => []
  | steps + 1, i, stop => match thing b i stop with
    | none => []
    | some (kind, start, next) =>
      let here := if kind == 0x86 then ((String.fromUTF8? (b.extract start next)).map ([·])).getD []
        else if kind == 0x30 || kind == 0xa0 then addresses b steps start next else []
      here ++ addresses b steps next stop

/-- `http://host[:port]/path`. Over HTTPS the same question would come up again. -/
def readUrl (url : String) : Option (String × Nat × String) := do
  guard (url.startsWith "http://" && httpClient.plain url && url.utf8ByteSize < 2000)
  let rest := (url.drop 7).toString
  let whole := (rest.takeWhile (· != '/')).toString
  let host := (whole.takeWhile (· != ':')).toString
  let port ← match (whole.drop host.length).toString with | "" => some 80 | p => Linux.Ip.number (p.drop 1).toString 65536
  let path := (rest.drop whole.length).toString
  guard (Linux.isHost host && port != 0)
  return (host, port, if path.isEmpty then "/" else path)

/-- not more than six -/
tsu function placesIn (data : bytes) -> ok (places : texts) := ok ((addresses data 200 0 data.size).eraseDups.take 6)
tsu function nextPlace (places : texts) -> yes (host : text, port : nat, path : text, places : texts) | no | other (places : texts) :=
  match places with
  | [] => no
  | p :: rest => match readUrl p with | some (host, port, path) => yes host port path rest | none => other rest
tsu function noLists -> ok (lists : bytes) := ok .empty
/-- only if it is one thing in DER and nothing else, or it would spoil the others -/
tsu function addList (lists : bytes, data : bytes) -> ok (lists : bytes) :=
  match thing data 0 data.size with
  | some (0x30, _, stop) => ok (if stop == data.size then lists ++ data else lists)
  | _ => ok lists

/-- fetches the lists that the certificates of the other side name, and looks into them. Ask before you send anything. `ok`: none of these certificates is on its list. One that names no list passes, as those have none that are good for some days only, or that somebody made at home. `revoked`: it was called back, so there is nothing left but to close. `unknown`: a list cannot be had, is too old or not signed by the right one. Whoever can cut you off from the list can bring this about, so to go on is a risk. `server` is for the names, see `dns.server`. A list may have 32 MB, and has `seconds` to come -/
tsu part check (conn : secure, server : address, seconds : nat) -> ok (conn : secure) | revoked (conn : handle) | unknown (conn : secure, why : reason)
  revocationPlaces
  placesIn
  noLists
  repeat
    nextPlace
      | no => break
      | other => continue
    httpClient.get most=33554432
      | failed => continue
    addList
  checkRevocation data=lists
    | revoked => return revoked
    | unknown => return unknown
  return ok

end Tsunagi.revocation
