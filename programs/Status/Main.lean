module
public import Tsunagi.Net
public import Tsunagi.Door
/-! Tells programs of this computer how the computer is, on the socket `.status`: `nc -U .status`. It shows what a careful
service does: it can open no file outside of its directory and start no program, has limits, and asks Linux who the other
side is. Only the user that it runs for and root get an answer. -/

public section
open Tsunagi

tsu cell answers : nat := 0
tsu cell owner : nat := 0
tsu function ownerIn (text : text) -> ok | bad writes owner := match text.toNat? with | some n => ok n | none => bad owner
tsu function allowed (user : nat) -> yes | no reads owner := if user == 0 || user == owner then yes else no
def mega (n : Nat) : Nat := n / 1048576
tsu function report (user : nat, memory : nat, free : nat, load : nat, seconds : nat, milliseconds : nat, ours : nat, diskFree : nat, diskAll : nat) -> ok (data : bytes) writes answers :=
  ok (s!"for user {user}, answer {answers + 1}\nmemory {mega free} of {mega memory} MB free\nload {load / 100}.{if load % 100 < 10 then "0" else ""}{load % 100}\nup {seconds / 3600} hours\ndisk {mega diskFree} of {mega diskAll} MB free\nthis program: {milliseconds} ms, {mega ours} MB\n").toUTF8 (answers + 1)

tsu part visit (conn : connection) -> done
  peerUser
    | err => close it=conn; return done
  allowed
    | no => close it=conn; return done
  systemInfo
    | err => close it=conn; return done
  usage memory=ours
    | err => close it=conn; return done
  diskSpace path="" free=diskFree all=diskAll
    | missing | err => close it=conn; return done
  report
  net.sendAll seconds=5
    | failed => close it=conn; return done
  close it=conn
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  nameProcess name="tsunagi-status"
  environment name="OWNER"
    | missing => print text="OWNER must be the number of a user\n"; exit status=1
  ownerIn
    | bad => print text="OWNER must be the number of a user\n"; exit status=1
  repeat
    listenLocal name=".status"
      | err => print text="cannot listen\n"; exit status=1
      | ok => break
      | taken =>
        -- Does anybody listen there, or has the last one only left the file?
        connectLocal name=".status"
          | ok => close it=conn; print text="there is one already\n"; exit status=1
          | err => removeOwnFile name=".status"
              | ok | missing => continue
              | err => print text="cannot remove .status\n"; exit status=1
  harden
    | err => close it=socket; print text="cannot harden\n"; exit status=1
  confine
    | err => close it=socket; print text="cannot confine\n"; exit status=1
  limitOpen most=100
    | err => close it=socket; exit status=1
  limitFileSize most=0
    | err => close it=socket; exit status=1
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
