module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/any.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

structure Any where
  type_url : _root_.String := ""
  value : _root_.ByteArray := .empty

def Any.writeAt : _root_.Nat → _root_.google.protobuf.Any → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.string).putUsual 1 m.type_url out
    let out := (_root_.Tsunagi.proto.bytes).putUsual 2 m.value out
    out

def Any.mergeAt : _root_.Nat → _root_.google.protobuf.Any → _root_.ByteArray → _root_.Option _root_.google.protobuf.Any
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.string).get r m fun v => { m with type_url := v }
      | 2 => (_root_.Tsunagi.proto.bytes).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.Any := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Any.write (m : _root_.google.protobuf.Any) : _root_.ByteArray := Any.writeAt 100 m
/-- `none`: this is no such message -/
def Any.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Any := Any.mergeAt 100 {} b

end google.protobuf
