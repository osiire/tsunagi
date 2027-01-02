module
public import Tsunagi
/-! The names of the operations in `Straight.lean`. They are here, so that what writes the C does not have all of them in it. -/
@[expose] public section
namespace Tsunagi.Boost
open Tsunagi Core Linux
/-- Which operation this is, as a function that `Straight.lean` has: an operation of Linux, or one of `standard`. Where the task waits or ends, it is none. -/
inductive Made | act (k : Nat) | standard (k : Nat)
def madeOf (name : String) (s : Sig) : Option Made :=
  if ["waitRead", "waitWrite", "waitEither", "sleepUntil", "finish", "exit"].contains name then none
  else match acts.findIdx? fun (n, a) => n == name && a.1 == s with
    | some k => some (.act k)
    | none => ((standard (T := [])).findIdx? fun (n, f) => n == name && f.sig == s).map .standard
def Made.name : Made → Lean.Name | .act k => `Tsunagi.Boost.Acts ++ .mkSimple s!"a{k}" | .standard k => `Tsunagi.Boost.Standard ++ .mkSimple s!"f{k}"
end Tsunagi.Boost
