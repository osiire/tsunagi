module
public import Tsunagi.Data.Protobuf
/-! Made of `google/protobuf/wrappers.proto` by `protoc-gen-tsunagi`. Do not change it here. -/

set_option linter.unusedVariables false
@[expose] public section
namespace google.protobuf

structure DoubleValue where
  value : _root_.Float := 0

def DoubleValue.writeAt : _root_.Nat → _root_.google.protobuf.DoubleValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.double).putUsual 1 m.value out
    out

def DoubleValue.mergeAt : _root_.Nat → _root_.google.protobuf.DoubleValue → _root_.ByteArray → _root_.Option _root_.google.protobuf.DoubleValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.double).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.DoubleValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def DoubleValue.write (m : _root_.google.protobuf.DoubleValue) : _root_.ByteArray := DoubleValue.writeAt 100 m
/-- `none`: this is no such message -/
def DoubleValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.DoubleValue := DoubleValue.mergeAt 100 {} b

structure FloatValue where
  value : _root_.Float32 := 0

def FloatValue.writeAt : _root_.Nat → _root_.google.protobuf.FloatValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.float).putUsual 1 m.value out
    out

def FloatValue.mergeAt : _root_.Nat → _root_.google.protobuf.FloatValue → _root_.ByteArray → _root_.Option _root_.google.protobuf.FloatValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.float).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.FloatValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def FloatValue.write (m : _root_.google.protobuf.FloatValue) : _root_.ByteArray := FloatValue.writeAt 100 m
/-- `none`: this is no such message -/
def FloatValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.FloatValue := FloatValue.mergeAt 100 {} b

structure Int64Value where
  value : _root_.Int64 := 0

def Int64Value.writeAt : _root_.Nat → _root_.google.protobuf.Int64Value → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.int64).putUsual 1 m.value out
    out

def Int64Value.mergeAt : _root_.Nat → _root_.google.protobuf.Int64Value → _root_.ByteArray → _root_.Option _root_.google.protobuf.Int64Value
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.int64).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.Int64Value := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Int64Value.write (m : _root_.google.protobuf.Int64Value) : _root_.ByteArray := Int64Value.writeAt 100 m
/-- `none`: this is no such message -/
def Int64Value.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Int64Value := Int64Value.mergeAt 100 {} b

structure UInt64Value where
  value : _root_.UInt64 := 0

def UInt64Value.writeAt : _root_.Nat → _root_.google.protobuf.UInt64Value → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.uint64).putUsual 1 m.value out
    out

def UInt64Value.mergeAt : _root_.Nat → _root_.google.protobuf.UInt64Value → _root_.ByteArray → _root_.Option _root_.google.protobuf.UInt64Value
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.uint64).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.UInt64Value := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def UInt64Value.write (m : _root_.google.protobuf.UInt64Value) : _root_.ByteArray := UInt64Value.writeAt 100 m
/-- `none`: this is no such message -/
def UInt64Value.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.UInt64Value := UInt64Value.mergeAt 100 {} b

structure Int32Value where
  value : _root_.Int32 := 0

def Int32Value.writeAt : _root_.Nat → _root_.google.protobuf.Int32Value → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.int32).putUsual 1 m.value out
    out

def Int32Value.mergeAt : _root_.Nat → _root_.google.protobuf.Int32Value → _root_.ByteArray → _root_.Option _root_.google.protobuf.Int32Value
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.int32).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.Int32Value := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def Int32Value.write (m : _root_.google.protobuf.Int32Value) : _root_.ByteArray := Int32Value.writeAt 100 m
/-- `none`: this is no such message -/
def Int32Value.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.Int32Value := Int32Value.mergeAt 100 {} b

structure UInt32Value where
  value : _root_.UInt32 := 0

def UInt32Value.writeAt : _root_.Nat → _root_.google.protobuf.UInt32Value → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.uint32).putUsual 1 m.value out
    out

def UInt32Value.mergeAt : _root_.Nat → _root_.google.protobuf.UInt32Value → _root_.ByteArray → _root_.Option _root_.google.protobuf.UInt32Value
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.uint32).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.UInt32Value := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def UInt32Value.write (m : _root_.google.protobuf.UInt32Value) : _root_.ByteArray := UInt32Value.writeAt 100 m
/-- `none`: this is no such message -/
def UInt32Value.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.UInt32Value := UInt32Value.mergeAt 100 {} b

structure BoolValue where
  value : _root_.Bool := false

def BoolValue.writeAt : _root_.Nat → _root_.google.protobuf.BoolValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.bool).putUsual 1 m.value out
    out

def BoolValue.mergeAt : _root_.Nat → _root_.google.protobuf.BoolValue → _root_.ByteArray → _root_.Option _root_.google.protobuf.BoolValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.bool).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.BoolValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def BoolValue.write (m : _root_.google.protobuf.BoolValue) : _root_.ByteArray := BoolValue.writeAt 100 m
/-- `none`: this is no such message -/
def BoolValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.BoolValue := BoolValue.mergeAt 100 {} b

structure StringValue where
  value : _root_.String := ""

def StringValue.writeAt : _root_.Nat → _root_.google.protobuf.StringValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.string).putUsual 1 m.value out
    out

def StringValue.mergeAt : _root_.Nat → _root_.google.protobuf.StringValue → _root_.ByteArray → _root_.Option _root_.google.protobuf.StringValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.string).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.StringValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def StringValue.write (m : _root_.google.protobuf.StringValue) : _root_.ByteArray := StringValue.writeAt 100 m
/-- `none`: this is no such message -/
def StringValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.StringValue := StringValue.mergeAt 100 {} b

structure BytesValue where
  value : _root_.ByteArray := .empty

def BytesValue.writeAt : _root_.Nat → _root_.google.protobuf.BytesValue → _root_.ByteArray
  | 0, _ => .empty
  | depth + 1, m =>
    let _ := depth
    let out := _root_.ByteArray.empty
    let out := (_root_.Tsunagi.proto.bytes).putUsual 1 m.value out
    out

def BytesValue.mergeAt : _root_.Nat → _root_.google.protobuf.BytesValue → _root_.ByteArray → _root_.Option _root_.google.protobuf.BytesValue
  | 0, _, _ => none
  | depth + 1, start, b =>
    let _ := depth
    _root_.Tsunagi.proto.fold b start fun m number r => match number with
      | 1 => (_root_.Tsunagi.proto.bytes).get r m fun v => { m with value := v }
      | _ => some m

instance : _root_.Inhabited _root_.google.protobuf.BytesValue := ⟨{}⟩
/-- the bytes of it. More than 100 messages within each other are left out -/
def BytesValue.write (m : _root_.google.protobuf.BytesValue) : _root_.ByteArray := BytesValue.writeAt 100 m
/-- `none`: this is no such message -/
def BytesValue.read (b : _root_.ByteArray) : _root_.Option _root_.google.protobuf.BytesValue := BytesValue.mergeAt 100 {} b

end google.protobuf
