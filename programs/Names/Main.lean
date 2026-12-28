module
public import Tsunagi
/-! `names HOST...` asks a DNS server for the addresses, IPv4 and IPv6. The server is in the variable `DNS_SERVER`, such as
`127.0.0.53:53`. Without it, it is the first one in `/etc/resolv.conf`. -/

public section
open Tsunagi

tsu function first (arguments : texts) -> ok (host : text, arguments : texts) | done :=
  match arguments with | [] => done | host :: rest => ok host rest
tsu function lines (host : text, addresses : texts) -> ok (text : text) := ok (String.join (addresses.map fun ip => s!"{host} {ip}\n"))
tsu cell failures : nat := 0
tsu function bad -> ok writes failures := ok (failures + 1)
tsu function status -> ok (status : nat) reads failures := ok (min failures 1)

tsu main
  arguments
    | err => exit status=2
  dns.server
    | bad => print text="DNS_SERVER must be like 127.0.0.53:53\n"; exit status=2
  repeat
    first
      | done => break
    dns.lookUpAll
      | found =>
        lines
        write
          | err => exit status=2
        continue
      | missing => print; bad; continue
  status
  exit
