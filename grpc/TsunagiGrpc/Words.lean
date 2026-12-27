module
public import TsunagiGrpc.Link
public import Tsunagi.Data.Base64
public import Tsunagi.Data.Hex
/-! What gRPC says over HTTP/2: which method, how long there is time, and how it went. -/

@[expose] public section
namespace Tsunagi.grpc
open http2

/-- Names, in small letters, and what they say. A name can be there more than once. -/
abbrev Headers := http2.Headers

/-- How a call ended. `code` 0 is good, and all others have names below. -/
structure Status where
  code : Nat := 0
  /-- For people. -/
  message : String := ""
  /-- What else comes with it. The names are in small letters, and do not begin with `grpc-`. -/
  trailers : Headers := []
  /-- The server has never seen the call, so it does no harm to ask again. Only for who asks. -/
  untouched : Bool := false

namespace Status
def cancelled (m : String := "") : Status := { code := 1, message := m }
def unknown (m : String := "") : Status := { code := 2, message := m }
def invalidArgument (m : String := "") : Status := { code := 3, message := m }
def deadlineExceeded (m : String := "") : Status := { code := 4, message := m }
def notFound (m : String := "") : Status := { code := 5, message := m }
def alreadyExists (m : String := "") : Status := { code := 6, message := m }
def permissionDenied (m : String := "") : Status := { code := 7, message := m }
def resourceExhausted (m : String := "") : Status := { code := 8, message := m }
def failedPrecondition (m : String := "") : Status := { code := 9, message := m }
def aborted (m : String := "") : Status := { code := 10, message := m }
def outOfRange (m : String := "") : Status := { code := 11, message := m }
def unimplemented (m : String := "") : Status := { code := 12, message := m }
def «internal» (m : String := "") : Status := { code := 13, message := m }
def unavailable (m : String := "") : Status := { code := 14, message := m }
def dataLoss (m : String := "") : Status := { code := 15, message := m }
def unauthenticated (m : String := "") : Status := { code := 16, message := m }
def name (s : Status) : String := #["OK", "CANCELLED", "UNKNOWN", "INVALID_ARGUMENT", "DEADLINE_EXCEEDED", "NOT_FOUND", "ALREADY_EXISTS", "PERMISSION_DENIED", "RESOURCE_EXHAUSTED",
  "FAILED_PRECONDITION", "ABORTED", "OUT_OF_RANGE", "UNIMPLEMENTED", "INTERNAL", "UNAVAILABLE", "DATA_LOSS", "UNAUTHENTICATED"][s.code]?.getD s!"CODE_{s.code}"
/-- One line for people. -/
def text (s : Status) : String := if s.message.isEmpty then s.name else s!"{s.name}: {s.message}"
end Status

/-- What a client asks for, without the messages. -/
structure Request where
  /-- `/package.Service/Method` -/
  method : String := ""
  /-- What the client sent besides (metadata). The names are in small letters. -/
  headers : Headers := []
/-- The value of a header. If it is there more than once, all of them with `, ` between them. -/
def Request.header (r : Request) (name : String) : Option String := match (r.headers.filter (·.1 == name)).map (·.2) with | [] => none | l => some (", ".intercalate l)

/-- A value that is no text goes as Base64, and then the name must end with `-bin`. -/
def binary (name : String) (b : ByteArray) : String × String := (name, ((base64.encode b).dropEndWhile (· == '=')).toString)
def ofBinary (s : String) : Option ByteArray := let s := (s.dropEndWhile (· == '=')).toString; base64.decode (s ++ "".pushn '=' ((4 - s.length % 4) % 4))

/-! ## Texts in headers -/

/-- Only characters that one can see, and spaces. All else, and `%`, is `%` and two digits. -/
def escaped (s : String) : String := .ofList (s.toUTF8.toList.flatMap fun c => if 32 ≤ c && c < 127 && c != 37 then [.ofNat c.toNat] else ['%', (hex.char (c / 16).toNat).toUpper, (hex.char (c % 16).toNat).toUpper])
def unescapedBytes : List UInt8 → List UInt8
  | 37 :: a :: b :: rest => match hex.value a, hex.value b with
    | some x, some y => (x * 16 + y) :: unescapedBytes rest
    | _, _ => 37 :: unescapedBytes (a :: b :: rest)
  | c :: rest => c :: unescapedBytes rest
  | [] => []
termination_by l => l.length
def unescaped (s : String) : String := ofBytes ⟨(unescapedBytes s.toUTF8.toList).toArray⟩

/-- Milliseconds of `10S` and the like. -/
def timeoutOf (s : String) : Option Nat :=
  let n := (s.dropEnd 1).toString
  if n.isEmpty || n.length > 8 || !n.all Char.isDigit then none else
  n.toNat?.bind fun n => match (s.takeEnd 1).toString with
    | "H" => some (n * 3600000) | "M" => some (n * 60000) | "S" => some (n * 1000) | "m" => some n | "u" => some ((n + 999) / 1000) | "n" => some ((n + 999999) / 1000000) | _ => none
def timeoutText (ms : Nat) : String := if ms < 100000000 then s!"{ms}m" else s!"{min (ms / 1000) 99999999}S"

/-- Those that gRPC and HTTP need themselves. Nobody else can set them, and nobody has to see them. -/
def ours (name : String) : Bool := name.startsWith ":" || name.startsWith "grpc-" || ["content-type", "te", "content-length", "user-agent", "host"].contains name
/-- What a program adds, without what would break the rest. -/
def plain (h : Headers) : Headers := h.filterMap fun (n, v) =>
  let n := n.toLower; let v := v.trimAscii.toString
  if ours n || !goodHeader (n, v) then none else some (n, ofBytes (v.toUTF8))
def isGrpc (type : String) : Bool := type == "application/grpc" || type.startsWith "application/grpc+" || type.startsWith "application/grpc;"

def answerHead : Headers := [(":status", "200"), ("content-type", "application/grpc")]
def Status.headers (s : Status) : Headers := ("grpc-status", toString s.code) :: (if s.message.isEmpty then [] else [("grpc-message", escaped s.message)]) ++ plain s.trailers
def Status.of (h : Headers) : Option Status := do
  let code ← (← h.lookup "grpc-status").toNat?
  return { code, message := unescaped ((h.lookup "grpc-message").getD ""), trailers := h.filter fun (n, _) => !ours n }
/-- When a call was broken off. -/
def ofFault : Nat → Status
  | 7 => { code := 14, message := "the server takes no more calls", untouched := true }
  | 8 => .cancelled "broken off by the other side"
  | 11 => .resourceExhausted "too much for the other side"
  | 4294967296 => .unavailable "the connection has ended"
  | n => .internal s!"HTTP/2 error {n}"
/-- When the answer is not of gRPC at all: something on the way has answered. -/
def ofHttp (status : String) : Status :=
  let m := s!"HTTP status {status}, and no answer of gRPC"
  match status with
  | "400" => .internal m | "401" => .unauthenticated m | "403" => .permissionDenied m | "404" => .unimplemented m | "429" | "502" | "503" | "504" => .unavailable m | _ => .unknown m

/-- A message with the five bytes that come before it. -/
def framed (b : ByteArray) : ByteArray := put32 b.size (ByteArray.empty.push 0) ++ b

end Tsunagi.grpc
