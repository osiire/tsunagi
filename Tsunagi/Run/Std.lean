module
public import Tsunagi.Check.Graph
public import Tsunagi.Run.Work
/-! Functions that every program has. They are plain Lean and know nothing of the outside. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}

def fn (sig : Sig) (run : Env T sig.needs → Did T sig) (plain : sig.plain = true := by rfl) : Fn T :=
  { sig, run := fun e c => (run e, c), plain }

open Short

def standard : List (String × Fn T) := [
  ("startsWith", fn ⟨[v "data" .bytes, v "start" .text], [("yes", []), ("no", [])]⟩ fun (data, start, _) =>
    if startsWith data start.toUTF8 then ⟨0, ()⟩ else ⟨1, ()⟩),
  ("atMost", fn ⟨[v "number" .nat, v "most" .nat], [("yes", []), ("no", [])]⟩ fun (n, most, _) =>
    if n ≤ most then ⟨0, ()⟩ else ⟨1, ()⟩),
  ("size", fn ⟨[v "data" .bytes], [("ok", [v "size" .nat])]⟩ fun (data, _) => ⟨0, data.size, ()⟩),
  ("join", fn ⟨[v "first" .bytes, v "second" .bytes], [("ok", [v "data" .bytes])]⟩ fun (a, b, _) => ⟨0, a ++ b, ()⟩),
  ("reasonText", fn ⟨[v "why" .reason], [("ok", [v "text" .text])]⟩ fun (why, _) => ⟨0, why.text, ()⟩),
  -- A text as a path below the directory of the program. No part of it may begin with a dot.
  ("pathOf", fn ⟨[v "text" .text], [("ok", [v "path" .path]), ("bad", [])]⟩ fun (s, _) =>
    if h : safe s.toUTF8.data.toList = true then ⟨0, ⟨s.toUTF8, h⟩, ()⟩ else ⟨1, ()⟩),
  ("placeOf", fn ⟨[v "outside" .outside, v "text" .text], [("ok", [v "path" .place]), ("bad", [])]⟩ fun (o, s, _) =>
    match Place.of o s.toUTF8 with | some p => ⟨0, p, ()⟩ | none => ⟨1, ()⟩),
  -- One name in a directory. In Lean this is `Place.child`. The directory has a name of its own here: if it were `path` too, `path=directory` would give the new place the name of the directory.
  ("placeIn", fn ⟨[v "within" .place, v "name" .text], [("ok", [v "path" .place]), ("bad", [])]⟩ fun (p, s, _) =>
    match p.child s.toUTF8 with | some p => ⟨0, p, ()⟩ | none => ⟨1, ()⟩),
  ("placeText", fn ⟨[v "path" .place], [("ok", [v "text" .text])]⟩ fun (p, _) => ⟨0, p.text, ()⟩),
  ("address", fn ⟨[v "text" .text], [("ok", [v "address" .address]), ("bad", [])]⟩ fun (s, _) =>
    match Address.read s with | some a => ⟨0, a, ()⟩ | none => ⟨1, ()⟩),
  ("addressText", fn ⟨[v "address" .address], [("ok", [v "text" .text])]⟩ fun (a, _) => ⟨0, a.text, ()⟩)]

end Tsunagi.Core
