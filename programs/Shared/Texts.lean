module
public import TsunagiHttp
/-! Texts that come from a form, and texts that go to a file. For the programs that keep what people write. -/

@[expose] public section
open Tsunagi

/-- Without control characters, and with \n at the end of lines. -/
def cleaned (s : String) : String :=
  ((s.replace "\r\n" "\n").toList.filter fun c => c == '\n' || c == '\t' || (c.val ≥ 32 && c.val != 127)) |> String.ofList |>.trimAsciiEnd.toString

def packChar : Char → List Char
  | '\\' => ['\\', '\\'] | '\n' => ['\\', 'n'] | '\t' => ['\\', 't'] | c => [c]
/-- A text as one line without tabs. -/
def packed (s : String) : String := String.ofList (s.toList.flatMap packChar)
def unpacked : List Char → List Char → Option String
  | '\\' :: '\\' :: rest, out => unpacked rest ('\\' :: out)
  | '\\' :: 'n' :: rest, out => unpacked rest ('\n' :: out)
  | '\\' :: 't' :: rest, out => unpacked rest ('\t' :: out)
  | '\\' :: _, _ => none
  | c :: rest, out => unpacked rest (c :: out)
  | [], out => some (String.ofList out.reverse)

theorem unpacked_char (c : Char) (rest out : List Char) :
    unpacked (packChar c ++ rest) out = unpacked rest (c :: out) := by
  unfold packChar
  split
  · simp [unpacked]
  · simp [unpacked]
  · simp [unpacked]
  · rw [List.singleton_append, unpacked] <;> simp_all
theorem unpacked_list (l out : List Char) :
    unpacked (l.flatMap packChar) out = some (String.ofList (out.reverse ++ l)) := by
  induction l generalizing out with
  | nil => simp [unpacked]
  | cons c rest ih => rw [List.flatMap_cons, unpacked_char, ih]; simp
/-- **Whatever text one writes comes back from the file as it was.** -/
theorem unpacked_packed (s : String) : unpacked (packed s).toList [] = some s := by
  simp only [packed, String.toList_ofList]; rw [unpacked_list]; simp
