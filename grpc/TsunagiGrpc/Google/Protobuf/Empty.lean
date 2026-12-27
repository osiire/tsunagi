module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/empty.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

structure Empty where

def Empty.writeAt : _root_.Nat → _root_.google.protobuf.Empty → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    out

def Empty.mergeAt : _root_.Nat → _root_.google.protobuf.Empty → _root_.ByteArray → _root_.Option _root_.google.protobuf.Empty
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.Empty := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Empty.write (m : _root_.google.protobuf.Empty) : _root_.ByteArray := Empty.writeAt 100 m
/-- `none`: this is no such message -/
def Empty.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Empty := Empty.mergeAt 100 {} b

end google.protobuf
