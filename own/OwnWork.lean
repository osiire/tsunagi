module
public import Tsunagi
public import TsunagiHttp
@[expose] public section
open Tsunagi
namespace Own
/-- All that a server calculates for one request: finds the end of the head, reads it, chooses, and writes the answer. -/
def one (rest : ByteArray) (today : Nat) : ByteArray :=
  match http.scan rest rest.size 0 with
  | .end i => match http.requestOf (rest.extract 0 (i - 4)) (rest.extract i rest.size) with
    | .ok now =>
      let r := now.request
      let a := r.fresh (if r.path == "/plain" then .text "hello, world\n" else .text "not found\n" 404)
      http.headBytes a (.size a.body.size) now.stays r.old today ++ a.body
    | .error r => http.headBytes { status := r.status } (.size r.says.utf8ByteSize) false false today ++ r.says.toUTF8
  | .bad => "bad".toUTF8
  | .none => .empty
end Own
