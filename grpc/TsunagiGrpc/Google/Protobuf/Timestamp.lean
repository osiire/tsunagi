module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/timestamp.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

structure Timestamp where
  seconds : _root_.Int64 := 0
  nanos : _root_.Int32 := 0

def Timestamp.writeAt : _root_.Nat → _root_.google.protobuf.Timestamp → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.int64).putUsual 1 m.seconds out
    let out := (_root_.Tsunagi.proto.int32).putUsual 2 m.nanos out
    out

def Timestamp.mergeAt : _root_.Nat → _root_.google.protobuf.Timestamp → _root_.ByteArray → _root_.Option _root_.google.protobuf.Timestamp
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.int64).get r m fun v => { m with seconds := v }
      | 2 => (_root_.Tsunagi.proto.int32).get r m fun v => { m with nanos := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.Timestamp := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Timestamp.write (m : _root_.google.protobuf.Timestamp) : _root_.ByteArray := Timestamp.writeAt 100 m
/-- `none`: this is no such message -/
def Timestamp.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Timestamp := Timestamp.mergeAt 100 {} b

end google.protobuf
