module
public import Tsunagi.Run.Machine
/-! A server is this program with a graph behind it: first the text, then its size in 8 bytes, then
`mark`. The graph is checked again when the server starts. -/

@[expose] public section
namespace Tsunagi.Core

def mark : ByteArray := "graph\x01\x02\x04".toUTF8

def pack (runner : ByteArray) (text : String) : ByteArray :=
  let text := text.toUTF8
  let size : ByteArray := ⟨(List.range 8).toArray.map fun i => UInt8.ofNat (text.size >>> (8 * i))⟩
  runner ++ text ++ size ++ mark

def unpack (file : ByteArray) : Option String := do
  if file.size < 16 || file.extract (file.size - 8) file.size != mark then none
  let end_ := file.size - 16
  let size := (List.range 8).foldr (fun i n => 256 * n + file[end_ + i]!.toNat) 0
  if size > end_ then none
  String.fromUTF8? (file.extract (end_ - size) end_)

/-- `own` are the functions of the program, `whens` those that may wait, and `cells` what all its tasks share. -/
def serveWith (T : Types) (own : List (String × Fn T)) (whens : List (String × When T)) (Γ : Ctx) (cells : Env T Γ) (args : List String) :
    IO UInt32 := do
  let some text := unpack (← IO.FS.readBinFile "/proc/self/exe")
    | throw (.userError "there is no graph behind this program")
  let raw ← IO.ofExcept (readProg text)
  unless raw.names.types.length == T.length do throw (.userError "the graph is of another program")
  match raw.prog (standard ++ own) Γ whens with
  | .error problems => for p in problems do IO.println p
                       return 1
  | .ok P =>
    if args == ["check"] then return 0
    if same : P.world.cells = Γ then P.run (same ▸ cells); return 0
    else return 1

/-- The same for a program that was written in Lean: its graph is a text in it. -/
def serveText (T : Types) (own : List (String × Fn T)) (whens : List (String × When T)) (Γ : Ctx) (cells : Env T Γ) (text : String) : IO UInt32 := do
  match (← IO.ofExcept (readProg text)).prog (standard ++ own) Γ whens with
  | .error problems => for p in problems do IO.println p
                       return 1
  | .ok P => if same : P.world.cells = Γ then P.run (same ▸ cells); return 0
             else return 1

end Tsunagi.Core
