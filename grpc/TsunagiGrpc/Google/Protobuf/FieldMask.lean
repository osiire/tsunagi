module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/field_mask.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

structure FieldMask where
  paths : _root_.Array _root_.String := #[]

def FieldMask.writeAt : _root_.Nat → _root_.google.protobuf.FieldMask → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.string).putEach 1 m.paths out
    out

def FieldMask.mergeAt : _root_.Nat → _root_.google.protobuf.FieldMask → _root_.ByteArray → _root_.Option _root_.google.protobuf.FieldMask
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.string).get r m fun v => { m with paths := m.paths.push v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.FieldMask := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def FieldMask.write (m : _root_.google.protobuf.FieldMask) : _root_.ByteArray := FieldMask.writeAt 100 m
/-- `none`: this is no such message -/
def FieldMask.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.FieldMask := FieldMask.mergeAt 100 {} b

end google.protobuf
