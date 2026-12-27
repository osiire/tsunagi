module
public import TsunagiGrpc.Calls
/-! Made of `Talk/talk.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace test.v1

structure Ask where
  name : _root_.String := ""
  count : _root_.Int32 := 0
  body : _root_.ByteArray := .empty

def Ask.writeAt : _root_.Nat → _root_.test.v1.Ask → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.string).putUsual 1 m.name out
    let out := (_root_.Tsunagi.proto.int32).putUsual 2 m.count out
    let out := (_root_.Tsunagi.proto.bytes).putUsual 3 m.body out
    out

def Ask.mergeAt : _root_.Nat → _root_.test.v1.Ask → _root_.ByteArray → _root_.Option _root_.test.v1.Ask
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.string).get r m fun v => { m with name := v }
      | 2 => (_root_.Tsunagi.proto.int32).get r m fun v => { m with count := v }
      | 3 => (_root_.Tsunagi.proto.bytes).get r m fun v => { m with body := v }
      | _ => some m

instance : _root_.Inhabited _root_.test.v1.Ask := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Ask.write (m : _root_.test.v1.Ask) : _root_.ByteArray := Ask.writeAt 100 m
/-- `none`: this is no such message -/
def Ask.read (b : _root_.ByteArray) : _root_.Option _root_.test.v1.Ask := Ask.mergeAt 100 {} b

structure Say where
  text : _root_.String := ""
  number : _root_.Int64 := 0
  body : _root_.ByteArray := .empty

def Say.writeAt : _root_.Nat → _root_.test.v1.Say → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.string).putUsual 1 m.text out
    let out := (_root_.Tsunagi.proto.int64).putUsual 2 m.number out
    let out := (_root_.Tsunagi.proto.bytes).putUsual 3 m.body out
    out

def Say.mergeAt : _root_.Nat → _root_.test.v1.Say → _root_.ByteArray → _root_.Option _root_.test.v1.Say
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.string).get r m fun v => { m with text := v }
      | 2 => (_root_.Tsunagi.proto.int64).get r m fun v => { m with number := v }
      | 3 => (_root_.Tsunagi.proto.bytes).get r m fun v => { m with body := v }
      | _ => some m

instance : _root_.Inhabited _root_.test.v1.Say := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Say.write (m : _root_.test.v1.Say) : _root_.ByteArray := Say.writeAt 100 m
/-- `none`: this is no such message -/
def Say.read (b : _root_.ByteArray) : _root_.Option _root_.test.v1.Say := Say.mergeAt 100 {} b

/-- which method of `Talk` a client wants -/
tsu function Talk.which (request : Tsunagi.grpc.Request) -> One | Many | Collect | Both | other :=
  match request.method with
  | "/test.v1.Talk/One" => One
  | "/test.v1.Talk/Many" => Many
  | "/test.v1.Talk/Collect" => Collect
  | "/test.v1.Talk/Both" => Both
  | _ => other
tsu function Talk.writeAsk (message : test.v1.Ask) -> ok (data : bytes) := ok message.write
/-- `bad`: with this status the call can end -/
tsu function Talk.readAsk (data : bytes) -> ok (message : test.v1.Ask) | bad (status : Tsunagi.grpc.Status) :=
  match _root_.test.v1.Ask.read data with | .some m => ok m | .none => bad (.internal "this is no test.v1.Ask")
tsu function Talk.writeSay (message : test.v1.Say) -> ok (data : bytes) := ok message.write
/-- `bad`: with this status the call can end -/
tsu function Talk.readSay (data : bytes) -> ok (message : test.v1.Say) | bad (status : Tsunagi.grpc.Status) :=
  match _root_.test.v1.Say.read data with | .some m => ok m | .none => bad (.internal "this is no test.v1.Say")
/-- asks the server. `seconds` is for all of it -/
tsu part Talk.One (message : test.v1.Ask, seconds : nat) -> ok (message : test.v1.Say) | failed (status : Tsunagi.grpc.Status)
  Talk.writeAsk
  Tsunagi.grpc.ask method="/test.v1.Talk/One"
    | failed => return failed
  Talk.readSay
    | bad => return failed
  return ok
/-- its name, for `grpc.openCall`. It takes one message, and gives a stream -/
tsu function Talk.Many -> ok (method : text) := ok "/test.v1.Talk/Many"
/-- its name, for `grpc.openCall` -/
tsu function Talk.Collect -> ok (method : text) := ok "/test.v1.Talk/Collect"
/-- its name, for `grpc.openCall` -/
tsu function Talk.Both -> ok (method : text) := ok "/test.v1.Talk/Both"

end test.v1
