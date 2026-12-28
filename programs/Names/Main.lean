module
public import Tsunagi
/-! `names HOST...` says which addresses the names have, IPv4 and IPv6. -/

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
