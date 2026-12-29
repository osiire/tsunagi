module
public import Tsunagi.Data.Bytes
/-! How Redis speaks (RESP3): what we ask is a list of byte strings, and what comes back is a `Value`. -/

@[expose] public section
namespace Tsunagi.redis

inductive Value where
  | text (b : ByteArray)
  | number (n : Int)
  /-- Redis says no. The first word is a code, such as `NOPERM`. -/
  | error (text : String)
  | nothing
  /-- Also a map: each key, and what belongs to it behind it. -/
  | list (l : List Value)
  /-- Nobody has asked for it, such as a message. It may come between any two answers. -/
  | push (l : List Value)
  deriving Inhabited

def crlf : ByteArray := ⟨#[13, 10]⟩
def bulk (b : ByteArray) : ByteArray := s!"${b.size}\r\n".toUTF8 ++ b ++ crlf
/-- One command, with what belongs to it. -/
def command (l : List ByteArray) : ByteArray := l.foldl (fun out b => out ++ bulk b) s!"*{l.length}\r\n".toUTF8
def ask (l : List String) : ByteArray := command (l.map (·.toUTF8))

/-! ## What comes -/

/-- What was found from some place on. -/
inductive Step (α : Type) where
  /-- The end of it is not here yet. -/
  | part
  | tooLong
  | bad
  | got (a : α) (next : Nat)

/-- Where the line ends that goes on at `i`. -/
def endOf (b : ByteArray) : (fuel i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i => if i + 1 ≥ b.size then none else if b[i]! == 13 && b[i + 1]! == 10 then some i else endOf b fuel (i + 1)
/-- Only digits, and not more than a length can have. -/
def natOf (b : ByteArray) : Option Nat :=
  if b.size == 0 || b.size > 18 then none else b.data.foldl (init := some 0) fun n c => n.bind fun n => if 48 ≤ c && c ≤ 57 then some (10 * n + (c.toNat - 48)) else none
def intOf (b : ByteArray) : Option Int :=
  if b[0]?.any (· == 45) then (natOf (b.extract 1 b.size)).map fun n => -Int.ofNat n else
  (natOf (if b[0]?.any (· == 43) then b.extract 1 b.size else b)).map Int.ofNat

/-- `n` of them, one behind the other. -/
def many (one : Nat → Step Value) : (n i : Nat) → List Value → Step (List Value)
  | 0, i, l => .got l.reverse i
  | n + 1, i, l => match one i with
    | .part => .part
    | .tooLong => .tooLong
    | .bad => .bad
    | .got v next => many one n next (v :: l)

/-- The value at `i`, in which there are values up to `depth` deep. No text in it may have more than `most` bytes. -/
def valueAt (b : ByteArray) (most : Nat) : (depth i : Nat) → Step Value
  | 0, _ => .bad
  | depth + 1, i =>
    match endOf b (b.size - i) (i + 1) with
    | none => .part
    | some e =>
      let line := b.extract (i + 1) e
      let next := e + 2
      let whole (make : ByteArray → Value) : Step Value :=
        if line == "-1".toUTF8 then .got .nothing next else
        match natOf line with
        | none => .bad
        | some n =>
          if n > most then .tooLong else if next + n + 2 > b.size then .part else
          if b[next + n]! != 13 || b[next + n + 1]! != 10 then .bad else .got (make (b.extract next (next + n))) (next + n + 2)
      let several (each : Nat) (make : List Value → Value) : Step Value :=
        if line == "-1".toUTF8 then .got .nothing next else
        match natOf line with
        | none => .bad
        | some n => match many (valueAt b most depth) (each * n) next [] with
          | .part => .part
          | .tooLong => .tooLong
          | .bad => .bad
          | .got l next => .got (make l) next
      match Char.ofNat b[i]!.toNat with
      | '+' | '#' | ',' | '(' => .got (.text line) next
      | '-' => .got (.error (String.fromUTF8Lossy line)) next
      | ':' => match intOf line with | some n => .got (.number n) next | none => .bad
      | '_' => .got .nothing next
      | '$' | '=' => whole .text
      | '!' => whole fun b => .error (String.fromUTF8Lossy b)
      | '*' | '~' => several 1 .list
      | '%' => several 2 .list
      | '>' => several 1 .push
      | _ => .bad

/-- As a text, if it is one. -/
def Value.asText : Value → Option String
  | .text b => some (String.fromUTF8Lossy b)
  | _ => none
/-- What belongs to this key of a map. -/
def Value.at (v : Value) (key : String) : Option Value :=
  let rec go : List Value → Option Value
    | k :: v :: rest => if k.asText == some key then some v else go rest
    | _ => none
  match v with | .list l => go l | _ => none

/-- Why Redis has said no. -/
structure Problem where
  /-- The first word of it, such as `WRONGPASS` for a wrong password and `NOPERM` if this user must not do that. Empty: something in `Server` cannot be, and `text` says what. -/
  code : String
  /-- All of it, for people. -/
  text : String
  deriving Repr, DecidableEq, Inhabited
def Problem.of (text : String) : Problem := { code := (text.splitOn " ").headD "", text }

end Tsunagi.redis
