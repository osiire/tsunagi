module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/struct.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

/-- `other` is a number that has no name here. -/
inductive NullValue where
  | NULL_VALUE
  | other (number : _root_.Int32)
  deriving BEq, DecidableEq
def NullValue.number : _root_.google.protobuf.NullValue → _root_.Int32
  | .NULL_VALUE => 0
  | .other n => n
def NullValue.ofNumber (n : _root_.Int32) : _root_.google.protobuf.NullValue :=
  if n == 0 then .NULL_VALUE else .other n
instance : _root_.Inhabited _root_.google.protobuf.NullValue := ⟨NullValue.ofNumber 0⟩
def NullValue.kind : _root_.Tsunagi.proto.Kind _root_.google.protobuf.NullValue := _root_.Tsunagi.proto.enum NullValue.number NullValue.ofNumber

mutual
structure Struct where
  /-- The last one counts, if a key is there twice: `proto.find`. -/
  fields : _root_.Array (_root_.String × Value) := #[]

/-- `kind` is one of these. -/
inductive Value.KindChoice where
  | null_value (value : _root_.google.protobuf.NullValue)
  | number_value (value : _root_.Float)
  | string_value (value : _root_.String)
  | bool_value (value : _root_.Bool)
  | struct_value (value : Struct)
  | list_value (value : ListValue)

structure Value where
  kind : _root_.Option Value.KindChoice := none

structure ListValue where
  values : _root_.Array Value := #[]
end

mutual
def Struct.writeAt : _root_.Nat → Struct → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.entry (_root_.Tsunagi.proto.string) (_root_.Tsunagi.proto.message (Value.writeAt depth) (fun _ => none)) "" {}).putEach 1 m.fields out
    out

def Value.writeAt : _root_.Nat → Value → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := match m.kind with
      | some (.null_value v) => (_root_.google.protobuf.NullValue.kind).put 1 v out
      | some (.number_value v) => (_root_.Tsunagi.proto.double).put 2 v out
      | some (.string_value v) => (_root_.Tsunagi.proto.string).put 3 v out
      | some (.bool_value v) => (_root_.Tsunagi.proto.bool).put 4 v out
      | some (.struct_value v) => (_root_.Tsunagi.proto.message (Struct.writeAt depth) (fun _ => none)).put 5 v out
      | some (.list_value v) => (_root_.Tsunagi.proto.message (ListValue.writeAt depth) (fun _ => none)).put 6 v out
      | none => out
    out

def ListValue.writeAt : _root_.Nat → ListValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.message (Value.writeAt depth) (fun _ => none)).putEach 1 m.values out
    out
end

mutual
def Struct.mergeAt : _root_.Nat → Struct → _root_.ByteArray → _root_.Option Struct
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.entry (_root_.Tsunagi.proto.string) (_root_.Tsunagi.proto.message (fun _ => .empty) (Value.mergeAt depth {})) "" {}).get r m fun v => { m with fields := m.fields.push v }
      | _ => some m

def Value.mergeAt : _root_.Nat → Value → _root_.ByteArray → _root_.Option Value
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.google.protobuf.NullValue.kind).get r m fun v => { m with kind := some (.null_value v) }
      | 2 => (_root_.Tsunagi.proto.double).get r m fun v => { m with kind := some (.number_value v) }
      | 3 => (_root_.Tsunagi.proto.string).get r m fun v => { m with kind := some (.string_value v) }
      | 4 => (_root_.Tsunagi.proto.bool).get r m fun v => { m with kind := some (.bool_value v) }
      | 5 => match r with | .bytes b => (Struct.mergeAt depth (match m.kind with | some (.struct_value v) => v | _ => {}) b).map fun v => { m with kind := some (.struct_value v) } | _ => some m
      | 6 => match r with | .bytes b => (ListValue.mergeAt depth (match m.kind with | some (.list_value v) => v | _ => {}) b).map fun v => { m with kind := some (.list_value v) } | _ => some m
      | _ => some m

def ListValue.mergeAt : _root_.Nat → ListValue → _root_.ByteArray → _root_.Option ListValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.message (fun _ => .empty) (Value.mergeAt depth {})).get r m fun v => { m with values := m.values.push v }
      | _ => some m
end

instance : _root_.Inhabited _root_.google.protobuf.Struct := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Struct.write (m : _root_.google.protobuf.Struct) : _root_.ByteArray := Struct.writeAt 100 m
/-- `none`: this is no such message -/
def Struct.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Struct := Struct.mergeAt 100 {} b

instance : _root_.Inhabited _root_.google.protobuf.Value := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Value.write (m : _root_.google.protobuf.Value) : _root_.ByteArray := Value.writeAt 100 m
/-- `none`: this is no such message -/
def Value.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Value := Value.mergeAt 100 {} b

instance : _root_.Inhabited _root_.google.protobuf.ListValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def ListValue.write (m : _root_.google.protobuf.ListValue) : _root_.ByteArray := ListValue.writeAt 100 m
/-- `none`: this is no such message -/
def ListValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.ListValue := ListValue.mergeAt 100 {} b

end google.protobuf
