module
public import Tsunagi public import TsunagiRedis public import TsunagiRedis.Tls
public section
open Tsunagi
/-! `hear HOST PORT OTHERS USER PASSWORD NAME CHANNEL PATTERN BEAT MOST KEEP WAIT COUNT SIZE PAUSE SECONDS TENTHS`: stays connected, hears CHANNEL and PATTERN, if there are such, and publishes COUNT messages `m0`, `m1`, ... to `out`, filled up to SIZE bytes, with PAUSE milliseconds between, and gives each SECONDS. Takes what it hears only after WAIT milliseconds. Goes when all is published and TENTHS of a second are over. -/
structure Plan where
  channel : String
  pattern : String
  wait : Nat
  count : Nat
  size : Nat
  pause : Nat
  seconds : Nat
  stay : Nat
tsu function begin_ (arguments : texts) -> ok (server : redis.Server, plan : Plan) | bad := match arguments with
  | [host, port, others, user, password, name, channel, pattern, beat, most, keep, wait, count, size, pause, seconds, stay] =>
    ok { host, port := port.toNat!, others := ((others.splitOn ",").filterMap (·.toNat?)).map (host, ·), user, password, name, channels := if channel == "" then [] else channel.splitOn ",", patterns := if pattern == "" then [] else [pattern], heartbeat := beat.toNat!, messageMost := most.toNat!, waitMost := keep.toNat! }
      { channel := (channel.splitOn ",").headD "", pattern, wait := wait.toNat!, count := count.toNat!, size := size.toNat!, pause := pause.toNat!, seconds := seconds.toNat!, stay := stay.toNat! * 100 }
  | _ => bad
tsu function namesOf (plan : Plan) -> ok (channel : text, pattern : text, milliseconds : nat) := ok plan.channel plan.pattern plan.wait
tsu function isThere (channel : text) -> yes | no := if channel == "" then no else yes
tsu function zero -> ok (round : nat, seen : nat) := ok 0 0
tsu function next (plan : Plan, round : nat) -> more (channel : text, body : bytes, seconds : nat, milliseconds : nat, round : nat) | over (milliseconds : nat) :=
  if round < plan.count then more "out" (s!"m{round}" ++ "".pushn '.' (plan.size - s!"m{round}".length)).toUTF8 plan.seconds plan.pause (round + 1) else over plan.stay
tsu function sentText (round : nat) -> ok (text : text) := ok s!"sent m{round - 1}\n"
tsu function refusedText (round : nat, why : text) -> ok (text : text) := ok s!"refused m{round - 1} {why}\n"
tsu function unknownText (round : nat, why : text) -> ok (text : text) := ok s!"unknown m{round - 1} {why}\n"
tsu function connectedText (version : text) -> ok (text : text) := ok s!"connected {version}\n"
tsu function brokenText (why : text) -> ok (text : text) := ok s!"broken {why}\n"
tsu function endText (problem : redis.Problem) -> ok (text : text) := ok s!"ended [{problem.code}] {problem.text}\n"
tsu function heardText (channel : text, received : redis.Received) -> ok (text : text) := ok s!"heard {channel}: {received.channel} {if received.body.size > 100 then toString received.body.size else received.text.getD "no text"}\n"
tsu function missedText (channel : text) -> ok (text : text) := ok s!"missed {channel}\n"

namespace hearer
tsu part watcher -> never
  zero
  repeat
    redis.watch
      | connected => redis.version; connectedText; print; continue
      | broken => brokenText; print; continue
      | ended => finish
tsu part listener (channel : text, milliseconds : nat) -> never
  isThere
    | no => finish
  afterMilliseconds
  sleepUntil
  repeat
    redis.receive
      | ended => print text="no more\n"; finish
      | missed => missedText; print; continue
      | got => heardText; print; continue
tsu part sender (plan : Plan) -> never
  zero
  repeat
    next
      | over =>
        afterMilliseconds
        sleepUntil
        redis.leave
        finish
      | more =>
        redis.publish
          | sent => sentText; print
          | refused => refusedText; print
          | unknown => unknownText; print
        afterMilliseconds
        sleepUntil
        continue
tsu part go (server : redis.Server, plan : Plan) -> never
  namesOf
  watcher.spawn
  sender.spawn
  listener.spawn
  listener.spawn channel=pattern
  redis.stay
    | closed => afterMilliseconds milliseconds=50; sleepUntil; print text="closed\n"; exit status=0
    | refused => endText; print; exit status=3
end hearer
tsu use hearer as safeHearer with redis as redisTls

tsu function trusting (server : redis.Server, trust : trust) -> ok (server : redis.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu main
  arguments
    | err => exit status=9
  begin_
    | bad => exit status=9
  environment name="TRUST" text=pem
    | missing => hearer.go
  bytesOf
  trustIn
    | bad => exit status=9
  trusting
  safeHearer.go
