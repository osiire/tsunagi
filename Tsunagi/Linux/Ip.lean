module
/-! IP addresses of both kinds, and how they are written. `tests/addresses.py` compares this with another program. -/

@[expose] public section
namespace Tsunagi.Linux

inductive Ip
  /-- IPv4: 127.0.0.1 is `0x7f000001`. -/
  | four (n : UInt32)
  /-- IPv6. `zone` is the number of the network card for an address like `fe80::1`, which counts only in one network, and else 0. -/
  | six (high low : UInt64) (zone : UInt32)
  deriving DecidableEq, Repr, Inhabited

namespace Ip
def isSix : Ip → Bool | .four _ => false | .six .. => true
/-- An IPv6 socket can talk with both kinds. Then Linux writes 1.2.3.4 as `::ffff:1.2.3.4`. Here it is always the first. -/
def plain (ip : Ip) : Ip := match ip with
  | .six high low _ => if high == 0 && low >>> 32 == 0xffff then .four low.toUInt32 else ip
  | _ => ip
/-- Only this computer: 127.0.0.1. -/
def here : Ip := .four 0x7f000001
@[simp] theorem isSix_four (n : UInt32) : (four n).isSix = false := rfl
@[simp] theorem isSix_six (high low : UInt64) (zone : UInt32) : (six high low zone).isSix = true := rfl
@[simp] theorem isSix_here : here.isSix = false := rfl

/-- The eight numbers of an IPv6 address. -/
def groups (high low : UInt64) : List Nat :=
  let parts (n : UInt64) := [48, 32, 16, 0].map fun (i : UInt64) => (n >>> i).toNat % 65536
  parts high ++ parts low
/-- As RFC 5952 wants it: the longest row of zeros is `::`, the first one if there are two. -/
def text : Ip → String
  | .four n => ".".intercalate ([24, 16, 8, 0].map fun (i : UInt32) => toString ((n >>> i).toNat % 256))
  | .six high low zone =>
    let l := groups high low
    let show_ (l : List Nat) := ":".intercalate (l.map fun n => String.ofList (Nat.toDigits 16 n))
    let zeros (i : Nat) := ((l.drop i).takeWhile (· == 0)).length
    let at_ := (List.range 8).foldl (fun best i => if zeros i > zeros best then i else best) 0
    (if zeros at_ < 2 then show_ l else show_ (l.take at_) ++ "::" ++ show_ (l.drop (at_ + zeros at_)))
      ++ if zone == 0 then "" else s!"%{zone}"

/-- Only digits, without a zero before them: some programs would read `010` as 8. -/
def number (s : String) (below : Nat) : Option Nat :=
  if s.isEmpty || s.length > 10 || !s.toList.all Char.isDigit || (s.length > 1 && s.startsWith "0") then none else
  let n := s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  if n < below then some n else none
def readFour (s : String) : Option UInt32 := do
  let parts ← (s.splitOn ".").mapM (number · 256)
  if parts.length == 4 then some (.ofNat (parts.foldl (256 * · + ·) 0)) else none
def readGroup (s : String) : Option Nat :=
  if s.isEmpty || s.length > 4 then none else
  s.toList.foldlM (init := 0) fun n c =>
    ("0123456789abcdef".toList.idxOf? c.toLower).map (16 * n + ·)
/-- `last`: at its end there may be an IPv4 address, which stands for two numbers. -/
def readGroups (s : String) (last : Bool) : Option (List Nat) :=
  if s.isEmpty then some [] else do
  let parts := s.splitOn ":"
  let end_ := parts.getLast!
  if last && end_.contains '.' then
    let n ← readFour end_
    return (← parts.dropLast.mapM readGroup) ++ [n.toNat / 65536, n.toNat % 65536]
  else parts.mapM readGroup
/-- `1.2.3.4`, `2001:db8::1` or `fe80::1%2`. -/
def read (s : String) : Option Ip :=
  if !s.contains ':' then (readFour s).map .four else do
  let (s, zone) ← match s.splitOn "%" with
    | [s] => some (s, 0)
    | [s, zone] => (number zone 4294967296).map (s, ·)
    | _ => none
  let l ← match s.splitOn "::" with
    | [_] => readGroups s true
    | [a, b] => do
      let a ← readGroups a false; let b ← readGroups b true
      if a.length + b.length < 8 then some (a ++ List.replicate (8 - a.length - b.length) 0 ++ b) else none
    | _ => none
  if l.length != 8 then none else
  let join (l : List Nat) : UInt64 := .ofNat (l.foldl (65536 * · + ·) 0)
  return (Ip.six (join (l.take 4)) (join (l.drop 4)) (.ofNat zone)).plain
end Ip
end Tsunagi.Linux
end
