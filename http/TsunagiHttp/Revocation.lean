module
public import Tsunagi.Tls
public import TsunagiHttp.Get
/-! Whether a certificate was called back before its time, for example since somebody has stolen the key. Who gives certificates out keeps
lists of those (CRL). Each certificate says where its list is, and the list is signed: so it may come over HTTP, as it is usual.

A list that was good is kept for the next time. Those who sign it look at it anew each time, and at its time, so nothing depends on what is kept. -/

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

/-! ## Lists that are kept -/

structure Kept where
  list : ByteArray
  /-- Until then it is not fetched again, in the milliseconds of `time`. -/
  until_ : Nat
/-- By their address, the last one first. -/
abbrev Lists := List (String × Kept)
/-- What was fetched this time. `none`: it could not be had. -/
abbrev Tried := List (String × Option ByteArray)
tsu cell kept : Lists := []
tsu cell lasts : nat := 3600

/-- How many bytes of lists are kept. -/
def room : Nat := 64000000
/-- The first ones for which there is room, and not more than 100. -/
def fitting (l : Lists) : Lists :=
  (l.take 100).foldr (fun k rest room => if k.2.list.size ≤ room then k :: rest (room - k.2.list.size) else rest room) (fun _ => []) room
def put (l : Lists) (url : String) (k : Kept) : Lists := fitting ((url, k) :: l.filter (·.1 != url))
/-- What there is to keep when all was good. A list that could not be had, or in whose place an older one was good, waits for five minutes: else each question would have to wait for it. -/
def keptAfter (l : Lists) (tried : Tried) (now seconds : Nat) : Lists :=
  tried.foldl (fun l (url, got) => match got with
    | some list => put l url ⟨list, now + 1000 * seconds⟩
    | none => match l.lookup url with | some k => put l url { k with until_ := now + 1000 * min seconds 300 } | none => l) l

/-- how long a list is good for before it is fetched again: an hour, if nothing is said. With 0 it is fetched each time. Who gives certificates out may call one back at any time, and that is seen only in a new list. If that cannot be had, the last one still counts, until the time that stands in it is over -/
tsu function lookAgain (seconds : nat) -> ok writes lasts := ok seconds

/-- not more than six -/
tsu function placesIn (data : bytes) -> ok (places : texts) := ok ((addresses data 200 0 data.size).eraseDups.take 6)
tsu function noneTried -> ok (tried : Tried) := ok []
tsu function noLists -> ok (lists : bytes) := ok .empty
/-- only `http`: over HTTPS the same question would come up again. `have_`: a list that needs no fetching, since it was fetched just now or is young enough. The second time, what is kept is no longer young enough for anything -/
tsu function nextPlace (places : texts, tried : Tried, second : Bool, began : time) -> yes (host : text, port : nat, path : text, url : text, places : texts) | have_ (data : bytes, places : texts) | other (places : texts) | no reads kept :=
  match places with
  | [] => no
  | url :: rest =>
    let old := kept.lookup url
    match tried.lookup url with
    | some (some list) => have_ list rest
    | some none => match old with | some k => have_ k.list rest | none => other rest
    | none => match old.filter fun k => !second && began.ms < k.until_, httpClient.readUrl "http" 80 url with
      | some k, _ => have_ k.list rest
      | none, some (host, port, path) => yes host port path url rest
      | none, none => other rest
tsu function addList (lists : bytes, data : bytes) -> ok (lists : bytes) := ok (lists ++ data)
/-- only if it is one thing in DER and nothing else, or it would spoil the others -/
tsu function isList (data : bytes) -> yes | no :=
  match thing data 0 data.size with | some (0x30, _, stop) => if stop == data.size then yes else no | _ => no
tsu function came (tried : Tried, url : text, data : bytes) -> ok (tried : Tried) := ok ((url, some data) :: tried)
tsu function cameNot (tried : Tried, url : text) -> old (tried : Tried, data : bytes) | none_ (tried : Tried) reads kept :=
  match kept.lookup url with | some k => old ((url, none) :: tried) k.list | none => none_ ((url, none) :: tried)

/-- All lists for these places. -/
tsu part gather (places : texts, server : address, seconds : nat, tried : Tried, second : Bool) -> ok (lists : bytes, tried : Tried)
  noLists
  after seconds=0 deadline=began
  repeat
    nextPlace
      | no => return ok
      | other => continue
      | have_ => addList; continue
    httpClient.get most=33554432
      | failed =>
        cameNot
          | none_ => continue
        addList
        continue
    isList
      | no =>
        cameNot
          | none_ => continue
        addList
        continue
    came
    addList

/-- whether a second look can end in another way: only if something was kept. Then that is over, or what came now in its place is wrong. The second time it is the other way round -/
tsu function others (places : texts, tried : Tried) -> yes (tried : Tried) | no reads kept :=
  let isKept (url : String) := (kept.lookup url).isSome
  if places.any fun url => isKept url && !((tried.lookup url).any (·.isNone)) then yes (tried.map fun (url, got) => (url, if isKept url then none else got)) else no
tsu function keep (tried : Tried, began : time) -> ok reads lasts writes kept := ok (keptAfter kept tried began.ms lasts)
tsu function theFirst -> ok (second : Bool) := ok false
tsu function theSecond -> ok (second : Bool) := ok true

/-- looks into the lists that the certificates of the other side name, and fetches those that are not kept from the last hour (see `lookAgain`). Ask before you send anything. `ok`: none of these certificates is on its list. One that names no list passes, as those have none that are good for some days only, or that somebody made at home. `revoked`: it was called back, so there is nothing left but to close. `unknown`: a list cannot be had, is too old or not signed by the right one. Whoever can cut you off from the list can bring this about, so to go on is a risk. `server` is for the names, see `dns.server`. A list may have 32 MB, and has `seconds` to come. Lists of 64 MB together are kept -/
tsu part check (conn : secure, server : address, seconds : nat) -> ok (conn : secure) | revoked (conn : handle) | unknown (conn : secure, why : reason)
  revocationPlaces
  placesIn
  noneTried
  theFirst
  gather
  checkRevocation data=lists
    | revoked => return revoked
    | ok => after seconds=0 deadline=began; keep; return ok
    | unknown =>
      others
        | no => return unknown
  theSecond
  gather
  checkRevocation data=lists
    | revoked => return revoked
    | unknown => return unknown
  after seconds=0 deadline=began
  keep
  return ok

end Tsunagi.revocation
