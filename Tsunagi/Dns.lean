module
public import Tsunagi.Net
/-! Asks a DNS server for the addresses of a name. Messages can get lost, so it asks three times. Anybody can send an
answer: only one with the right number, from the server, to our question counts. Still, who is on the way can lie. TLS notices that. -/

public section
namespace Tsunagi.dns

@[expose] def two (n : Nat) : ByteArray := ⟨#[.ofNat (n / 256), .ofNat n]⟩
@[expose] def twoAt (b : ByteArray) (i : Nat) : Nat := 256 * (b.data.getD i 0).toNat + (b.data.getD (i + 1) 0).toNat
/-- What one can ask for: A records are for IPv4 and have 4 bytes, AAAA are for IPv6 and have 16. -/
@[expose] def four : Nat := 1
@[expose] def six : Nat := 28
/-- The question for records of a name, without the number before it. -/
@[expose] def question (host : String) (kind : Nat) : Option ByteArray :=
  let parts := (host.splitOn ".").filter (!·.isEmpty) |>.map (·.toUTF8)
  if parts.isEmpty || parts.any (·.size > 63) || host.utf8ByteSize > 250 then none else
  some (parts.foldl (fun b p => (b.push (.ofNat p.size)) ++ p) .empty ++ ⟨#[0]⟩ ++ two kind ++ two 1)
/-- Where a name ends that begins at `i`. It can end with a pointer to another place, which we need not follow. -/
@[expose] def nameEnd (b : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => let n := (b.data.getD i 0).toNat; if n == 0 then i + 1 else if n ≥ 192 then i + 2 else nameEnd b fuel (i + 1 + n)
@[expose] def number (b : ByteArray) : Nat := b.toList.foldl (fun n c => 256 * n + c.toNat) 0
@[expose] def addressIn (kind : Nat) (b : ByteArray) : Option Linux.Ip :=
  if kind == four && b.size == 4 then some (.four (.ofNat (number b)))
  else if kind == six && b.size == 16 then some (.six (.ofNat (number (b.extract 0 8))) (.ofNat (number (b.extract 8 16))) 0) else none
@[expose] def records (b : ByteArray) (kind : Nat) : Nat → Nat → List String → List String
  | 0, _, l => l.reverse
  | n + 1, i, l =>
    let i := nameEnd b 128 i
    let size := twoAt b (i + 8)
    if i + 10 + size > b.size then l.reverse else
    let ip := if twoAt b i == kind then addressIn kind (b.extract (i + 10) (i + 10 + size)) else none
    records b kind n (i + 10 + size) (match ip with | some ip => ip.text :: l | none => l)

tsu function ask (host : text, kind : nat, number : bytes) -> ok (data : bytes) | bad :=
  match question host kind with
  | some q => ok (number ++ two 0x100 ++ two 1 ++ two 0 ++ two 0 ++ two 0 ++ q)
  | none => bad
tsu function answer (host : text, kind : nat, asked : bytes, data : bytes, server : address, address : address) -> ok (addresses : texts) | none (text : text) | other :=
  -- Its number, that it is an answer, and the question again.
  if server != address || data.size < 12 || data.extract 0 2 != asked.extract 0 2 || (data.data.getD 2 0) &&& 128 == 0
      || data.extract 12 asked.size != asked.extract 12 asked.size then other else
  match twoAt data 2 % 16, records data kind (twoAt data 6) asked.size [] with
  | 3, _ => none s!"{host}: there is no such name\n"
  | 0, [] => none s!"{host}: it has no {if kind == six then "IPv6" else "IPv4"} address\n"
  | 0, l => ok l
  | e, _ => none s!"{host}: the server has problem {e}\n"
tsu function noAnswer (host : text) -> ok (text : text) := ok s!"{host}: no answer\n"

tsu function usual -> ok (where_ : text) := ok "127.0.0.53:53"
tsu function attempts -> ok (left : nat) := ok 3
tsu function another (left : nat) -> yes (left : nat) | no := if left == 0 then no else yes (left - 1)

/-- waits a second for the answer. All else that comes is thrown away. -/
tsu part waitAnswer (udp : udp, host : text, kind : nat, asked : bytes, server : address) -> late (udp : udp) | failed (udp : udp) | found (udp : udp, addresses : texts) | missing (udp : udp, text : text)
  after seconds=1
  repeat
    waitRead conn=udp
      | timeout => return late
      | err => return failed
    receiveFrom
      | again => continue
      | err => return failed
      | got => answer
          | other => continue
          | ok => return found
          | none => return missing

/-- any port of ours, for a server of this kind -/
tsu function anyPort (server : address) -> ok (own : address) := ok ⟨if server.ip.isSix then .six 0 0 0 else .four 0, 0⟩

tsu part lookUpKind (host : text, kind : nat, server : address) -> found (addresses : texts) | missing (text : text)
  random size=2 data=number
    | err => noAnswer; return missing
  ask data=asked
    | bad => noAnswer; return missing
  anyPort
  udpAt address=own
    | err => noAnswer; return missing
  attempts
  repeat
    another
      | no => close it=udp; noAnswer; return missing
    sendTo address=server data=asked
      | err => close it=udp; noAnswer; return missing
      | ok | again =>
        waitAnswer
          | late => continue
          | failed => close it=udp; noAnswer; return missing
          | found => close it=udp; return found
          | missing => close it=udp; return missing

tsu function kinds -> ok (four : nat, six : nat) := ok four six
/-- What `/etc/resolv.conf` says. Names with fewer than `dots` points are first looked for in the domains of `search`. -/
structure Settings where
  servers : List Address := []
  search : List String := []
  dots : Nat := 1
@[expose] def Settings.read (data : ByteArray) : Settings :=
  ((String.fromUTF8? data).getD "").splitOn "\n" |>.foldl (init := {}) fun s line =>
    match line.split (fun c => c == ' ' || c == '\t' || c == '\r') |>.toList.map (·.toString) |>.filter (!·.isEmpty) with
    | "nameserver" :: ip :: _ => match Linux.Ip.read ip with | some ip => { s with servers := s.servers ++ [⟨ip, 53⟩] } | none => s
    -- The last one counts. A point alone is the root, where the name itself is looked for anyway.
    | "search" :: l => { s with search := (l.filter (· != ".")).take 6 }
    | "domain" :: name :: _ => { s with search := [name].filter (· != ".") }
    | "options" :: l => l.foldl (init := s) fun s o => if o.startsWith "ndots:" then { s with dots := min 15 ((o.drop 6).toString.toNat?.getD s.dots) } else s
    | _ => s
/-- What to ask for, one after the other. The domains are for the servers in the same file: another one need not know them. A name with a point at its end is whole. -/
@[expose] def Settings.names (s : Settings) (host : String) (server : Address) : List String :=
  if host.endsWith "." || !s.servers.contains server then [host] else
  let longer := s.search.map fun d => s!"{host}.{d}"
  if (host.splitOn ".").length > s.dots then host :: longer else longer ++ [host]

tsu function names (host : text, server : address, data : bytes) -> ok (names : texts, text : text) :=
  ok ((Settings.read data).names host server) s!"{host}: there is no such name\n"
tsu function nextName (names : texts) -> yes (name : text, names : texts) | no := match names with | [] => no | name :: names => yes name names
/-- What to say in the end is what was said of the name itself. A server that is silent is not asked for more. -/
tsu function said (host : text, name : text, text : text, last : text) -> next (text : text) | silent (text : text) :=
  if last == s!"{name}: no answer\n" then silent s!"{host}: no answer\n" else next (if name == host then last else text)
/-- like `lookUpKind`, but also in the domains that `/etc/resolv.conf` names -/
tsu part lookUpHere (host : text, kind : nat, server : address) -> found (addresses : texts) | missing (text : text)
  nameSettings
    | missing =>
      lookUpKind
        | missing => return missing
      return found
  names
  repeat
    nextName
      | no => return missing
    lookUpKind host=name text=last
      | found => return found
      | missing =>
        said
          | silent => return missing
          | next => continue

/-- the IPv4 addresses of a name, such as `10.0.0.1`. `text` is a line for people that says why there is none -/
tsu part lookUp (host : text, server : address) -> found (addresses : texts) | missing (text : text)
  kinds
  lookUpHere kind=four
    | missing => return missing
  return found
/-- the IPv6 addresses of a name, such as `2001:db8::1` -/
tsu part lookUpSix (host : text, server : address) -> found (addresses : texts) | missing (text : text)
  kinds
  lookUpHere kind=six
    | missing => return missing
  return found

tsu function both (addresses : texts, more : texts) -> ok (addresses : texts) := ok (addresses ++ more)
/-- of a name that has neither, not what the last answer said -/
tsu function neither (host : text, text : text) -> ok (text : text) := ok (if text == s!"{host}: it has no IPv6 address\n" then s!"{host}: it has no address\n" else text)
/-- all addresses of a name, first the IPv4 ones -/
tsu part lookUpAll (host : text, server : address) -> found (addresses : texts) | missing (text : text)
  lookUp
    | missing =>
      lookUpSix
        | missing => neither; return missing
      return found
  lookUpSix addresses=more
    | missing => return found
  both
  return found

/-- `host` as an address, if it is one -/
tsu function direct (host : text, port : nat) -> yes (addresses : texts) | no := if (Linux.Ip.read host).isSome then yes [host] else no
/-- no more than three: who has many addresses that do not answer would take too long -/
tsu function firstThree (addresses : texts) -> ok (addresses : texts, why : reason) := ok (addresses.take 3) .unreachable
tsu function next (addresses : texts, port : nat) -> yes (address : address, addresses : texts) | no :=
  if port == 0 || port ≥ 65536 then no else
  match addresses with
  | a :: rest => match Linux.Ip.read a with | some ip => yes ⟨ip, .ofNat port⟩ rest | none => no
  | [] => no
tsu function reasonLine (host : text, why : reason) -> ok (text : text) := ok s!"{host}: {why.text}\n"

/-- one after the other, until one answers. `why` is what the last one said -/
tsu part connectToFirst (addresses : texts, port : nat, seconds : nat) -> ok (conn : connection) | failed (why : reason)
  firstThree
  repeat
    next
      | no => return failed
    net.connectTo
      | failed => continue
    return ok

/-- a new connection to a name or an IP address. It tries the IPv4 addresses, and then the IPv6 ones, at most three of each; each has `seconds`. `text` is a line for people -/
tsu part connectTo (host : text, port : nat, server : address, seconds : nat) -> ok (conn : connection) | failed (text : text)
  direct
    | yes =>
      connectToFirst
        | failed => reasonLine; return failed
      return ok
  lookUp
    | missing =>
      lookUpSix
        | missing => neither; return failed
      connectToFirst
        | failed => reasonLine; return failed
      return ok
  connectToFirst
    | ok => return ok
  lookUpSix
    | missing => reasonLine; return failed
  connectToFirst
    | failed => reasonLine; return failed
  return ok

tsu function firstServer (data : bytes) -> ok (server : address) | none := match (Settings.read data).servers with | a :: _ => ok a | [] => none
/-- the server in the variable `DNS_SERVER`, or the first one in `/etc/resolv.conf`, or that of this computer, 127.0.0.53:53 -/
tsu part server -> ok (server : address) | bad
  environment name="DNS_SERVER" text=where_
    | missing =>
      nameSettings
        | missing => usual
        | ok =>
          firstServer
            | ok => return ok
            | none => usual
  address text=where_ address=server
    | bad => return bad
  return ok

end Tsunagi.dns
