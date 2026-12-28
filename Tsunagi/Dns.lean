module
public import Tsunagi.Net
/-! The addresses of a name, found as libc finds them: first in `/etc/hosts`, then from the servers and with the settings in `/etc/resolv.conf`. It is not libc that does it, since
that would open files and sockets which the table does not know, and hold up all tasks. Messages can get lost, so it asks three times. Anybody can send an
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
tsu function answer (host : text, kind : nat, asked : bytes, data : bytes, server : address, address : address) -> ok (addresses : texts) | none (text : text) | refused (text : text) | cut (addresses : texts) | other :=
  -- Its number, that it is an answer, and the question again.
  if server != address || data.size < 12 || data.extract 0 2 != asked.extract 0 2 || (data.data.getD 2 0) &&& 128 == 0
      || data.extract 12 asked.size != asked.extract 12 asked.size then other else
  let found := records data kind (twoAt data 6) asked.size []
  -- It was too long for UDP.
  if (data.data.getD 2 0) &&& 2 != 0 then cut found else
  match twoAt data 2 % 16, found with
  | 3, _ => none s!"{host}: there is no such name\n"
  | 0, [] => none s!"{host}: it has no {if kind == six then "IPv6" else "IPv4"} address\n"
  | 0, l => ok l
  | e, _ => refused s!"{host}: the server has problem {e}\n"
tsu function noAnswer (host : text) -> ok (text : text) := ok s!"{host}: no answer\n"

tsu function usual -> ok (server : address) := ok ⟨.four 0x7f000035, 53⟩

/-- What `/etc/resolv.conf` says. Names with fewer than `dots` points are first looked for in the domains of `search`. Each server is asked `tries` times and has `seconds` each time. -/
structure Settings where
  servers : List Address := []
  search : List String := []
  dots : Nat := 1
  tries : Nat := 3
  seconds : Nat := 1
@[expose] def words (line : String) : List String := line.split (fun c => c == ' ' || c == '\t' || c == '\r') |>.toList.map (·.toString) |>.filter (!·.isEmpty)
@[expose] def linesOf (data : ByteArray) : List String := ((String.fromUTF8? data).getD "").splitOn "\n"
@[expose] def Settings.option (s : Settings) (o : String) : Settings :=
  match o.splitOn ":" with
  | [name, n] => match name, n.toNat? with
    | "ndots", some n => { s with dots := min 15 n }
    | "attempts", some n => { s with tries := max 1 (min 5 n) }
    | "timeout", some n => { s with seconds := max 1 (min 30 n) }
    | _, _ => s
  | _ => s
@[expose] def Settings.read (data : ByteArray) : Settings :=
  linesOf data |>.foldl (init := {}) fun s line => match words line with
    -- Three at most, as with libc.
    | "nameserver" :: ip :: _ => match Linux.Ip.read ip with | some ip => { s with servers := List.take 3 (s.servers ++ [(⟨ip, 53⟩ : Address)]) } | none => s
    -- The last one counts. A point alone is the root, where the name itself is looked for anyway.
    | "search" :: l => { s with search := (l.filter (· != ".")).take 32 }
    | "domain" :: name :: _ => { s with search := [name].filter (· != ".") }
    | "options" :: l => l.foldl (·.option ·) s
    | _ => s
/-- To begin with this server. The others in the file come after it if it is one of them. If not, neither they nor the domains have to do with it. -/
@[expose] def Settings.from_ (s : Settings) (server : Address) : Settings :=
  if s.servers.contains server then { s with servers := server :: s.servers.filter (· != server) } else { s with servers := [server], search := [] }
/-- What to ask for, one after the other. A name with a point at its end is whole. -/
@[expose] def Settings.names (s : Settings) (host : String) : List String :=
  if host.endsWith "." then [host] else
  let longer := s.search.map fun d => s!"{host}.{d}"
  if (host.splitOn ".").length > s.dots then host :: longer else longer ++ [host]

/-- What is known of a name without asking anybody: it is an address, or `/etc/hosts` has it. `localhost` is always this computer. -/
@[expose] def known (hosts : ByteArray) (host : String) (kinds : List Nat) : List String :=
  if (Linux.Ip.read host).isSome then [host] else
  let host := host.toLower
  let all := linesOf hosts |>.filterMap fun line => match words (line.takeWhile (· != '#')).toString with
    | ip :: names => if names.any (·.toLower == host) then Linux.Ip.read ip else none
    | [] => none
  let of (l : List Linux.Ip) := kinds.flatMap fun k => l.filter fun ip => ip.isSix == (k == six)
  let here := if host == "localhost" || host.endsWith ".localhost" then of [.four 0x7f000001, .six 0 1 0] else []
  ((if (of all).isEmpty then here else of all).map (·.text)).eraseDups
tsu function knownOf (host : text, hosts : bytes, kind : nat) -> yes (addresses : texts) | no := match known hosts host [kind] with | [] => no | l => yes l
tsu function knownAll (host : text, hosts : bytes) -> yes (addresses : texts) | no := match known hosts host [four, six] with | [] => no | l => yes l

tsu function tries (settings : Settings) -> ok (left : nat) := ok settings.tries
tsu function another (left : nat) -> yes (left : nat) | no := if left == 0 then no else yes (left - 1)
tsu function patience (settings : Settings) -> ok (seconds : nat) := ok settings.seconds

/-- waits for the answer. All else that comes is thrown away. -/
tsu part waitAnswer (udp : udp, host : text, kind : nat, asked : bytes, server : address, seconds : nat) -> late (udp : udp) | failed (udp : udp) | found (udp : udp, addresses : texts) | missing (udp : udp, text : text) | refused (udp : udp, text : text) | cut (udp : udp, addresses : texts)
  after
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
          | refused => return refused
          | cut => return cut

/-- Over TCP the length stands before each message. -/
tsu function framed (asked : bytes) -> ok (data : bytes) := ok (two asked.size ++ asked)
tsu function nothingYet -> ok (data : bytes) := ok .empty
tsu function joined (data : bytes, more : bytes) -> whole (data : bytes) | rest (data : bytes) :=
  let all := data ++ more
  if all.size ≥ 2 && all.size ≥ 2 + twoAt all 0 then whole (all.extract 2 (2 + twoAt all 0)) else rest all
/-- the same question once more, for an answer that was too long for UDP -/
tsu part askLong (host : text, kind : nat, asked : bytes, server : address, seconds : nat) -> found (addresses : texts) | missing (text : text) | refused (text : text) | failed
  net.connectTo address=server
    | failed => return failed
  framed
  net.sendAll
    | failed => close it=conn; return failed
  nothingYet
  after
  repeat
    net.receiveBy most=65536 data=more
      | eof | late => net.close; return failed
      | failed => close it=conn; return failed
    joined
      | rest => continue
      | whole => break
  net.close
  answer address=server
    | other | cut => return failed
    | refused => return refused
    | none => return missing
  return found

/-- any port of ours, for a server of this kind -/
tsu function anyPort (server : address) -> ok (own : address) := ok ⟨if server.ip.isSix then .six 0 0 0 else .four 0, 0⟩
/-- what was there of a long answer is better than none -/
tsu function some_ (addresses : texts) -> yes (addresses : texts) | no := if addresses.isEmpty then no else yes addresses

/-- `other`: this server does not help, so ask the next one -/
tsu part askServer (host : text, kind : nat, server : address, settings : Settings, asked : bytes) -> found (addresses : texts) | missing (text : text) | other (text : text)
  anyPort
  udpAt address=own
    | err => noAnswer; return other
  patience
  tries
  repeat
    another
      | no => close it=udp; noAnswer; return other
    sendTo address=server data=asked
      | err => close it=udp; noAnswer; return other
      | ok | again =>
        waitAnswer
          | late => continue
          | failed => close it=udp; noAnswer; return other
          | found => close it=udp; return found
          | missing => close it=udp; return missing
          | refused => close it=udp; return other
          | cut =>
            close it=udp
            askLong
              | found => some_
                  | yes => return found
                  | no => noAnswer; return other
              | missing => return missing
              | refused => return other
              | failed =>
                some_
                  | yes => return found
                  | no => noAnswer; return other

tsu function nextServer (settings : Settings) -> yes (server : address, rest : Settings) | no := match settings.servers with | [] => no | a :: l => yes a { settings with servers := l }
/-- without those that did not help -/
tsu function beginWith (server : address, rest : Settings) -> ok (settings : Settings) := ok { rest with servers := server :: rest.servers }

/-- asks one server after the other. `settings` has in the end only those from the one on that has answered, so that nobody waits for the others again -/
tsu part lookUpKind (host : text, kind : nat, settings : Settings) -> found (addresses : texts) | missing (text : text, settings : Settings)
  random size=2 data=number
    | err => noAnswer; return missing
  ask data=asked
    | bad => noAnswer; return missing
  noAnswer
  nextServer
    | no => return missing
  repeat
    askServer settings=rest
      | found => return found
      | missing => beginWith; return missing
      | other =>
        nextServer settings=rest
          | no => return missing
          | yes => continue

tsu function kinds -> ok (four : nat, six : nat) := ok four six
tsu function namesOf (host : text, server : address, settings : bytes) -> ok (names : texts, settings : Settings, text : text) :=
  let s := (Settings.read settings).from_ server
  ok (s.names host) s s!"{host}: there is no such name\n"
tsu function nextName (names : texts) -> yes (name : text, names : texts) | no := match names with | [] => no | name :: names => yes name names
/-- What to say in the end is what was said of the name itself. If all servers are silent, they are not asked for more. -/
tsu function said (host : text, name : text, text : text, last : text) -> next (text : text) | silent (text : text) :=
  if last == s!"{name}: no answer\n" then silent s!"{host}: no answer\n" else next (if name == host then last else text)
/-- in `/etc/hosts`, and then from the servers, also in the domains that `/etc/resolv.conf` names -/
tsu part lookUpHere (host : text, kind : nat, server : address) -> found (addresses : texts) | missing (text : text)
  nameSettings
  knownOf
    | yes => return found
  namesOf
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
  nameSettings
  knownAll
    | yes => return found
  lookUp
    | missing =>
      lookUpSix
        | missing => neither; return missing
      return found
  lookUpSix addresses=more
    | missing => return found
  both
  return found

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
  nameSettings
  knownAll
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

tsu function firstServer (settings : bytes) -> ok (server : address) | none := match (Settings.read settings).servers with | a :: _ => ok a | [] => none
/-- the first server in `/etc/resolv.conf`, or that of this computer, 127.0.0.53:53, if there is none. Given to the other parts here, it stands for the whole file: the others in it are asked too when this one does not help. Any other address can be given to them as well, and then it alone is asked -/
tsu part server -> ok (server : address)
  nameSettings
  firstServer
    | none => usual
  return ok

end Tsunagi.dns
