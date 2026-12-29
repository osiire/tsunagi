module
public import Tsunagi.Data.Bytes
/-! What has come and nobody has taken yet. It stays when the connection breaks. -/

@[expose] public section
namespace Tsunagi.redis

/-- First in, first out. The oldest are at the beginning of `front`, the newest at the beginning of `back`. -/
structure Row (α : Type) where
  front : List α := []
  back : List α := []
def Row.toList (r : Row α) : List α := r.front ++ r.back.reverse
def Row.push (r : Row α) (a : α) : Row α := { r with back := a :: r.back }
def Row.take (r : Row α) : Option (α × Row α) := match r.front with
  | a :: front => some (a, { r with front })
  | [] => match r.back.reverse with
    | a :: front => some (a, { front })
    | [] => none
theorem Row.push_toList (r : Row α) (a : α) : (r.push a).toList = r.toList ++ [a] := by simp [push, toList]
/-- **What is taken is the oldest, and all else stays in its order.** -/
theorem Row.take_toList (r : Row α) : r.take.map (fun (a, r) => a :: r.toList) = if r.toList = [] then none else some r.toList := by
  obtain ⟨front, back⟩ := r
  cases front with
  | cons a front => simp [take, toList]
  | nil => cases h : back.reverse with
    | nil => simp [take, toList, h]
    | cons a l => simp [take, toList, h]

/-- What somebody has published. -/
structure Received where
  channel : String
  body : ByteArray
/-- The body as a text, if it is one. -/
def Received.text (r : Received) : Option String := String.fromUTF8? r.body

inductive Item where
  | message (m : Received)
  /-- From here on everything is heard. Before that, something may be gone. -/
  | missed
def Received.size (m : Received) : Nat := m.channel.utf8ByteSize + m.body.size + 100

/-- For one channel. -/
structure Box where
  items : Row Item := {}
  /-- About how many bytes. -/
  size : Nat := 0
def Box.toList (b : Box) : List Item := b.items.toList
/-- One more. If that would be too much, all from before goes away. -/
def Box.add (b : Box) (most : Nat) (m : Received) : Box :=
  if b.size + m.size ≤ most then ⟨b.items.push (.message m), b.size + m.size⟩ else ⟨{ front := [.missed], back := [.message m] }, m.size⟩
/-- We hear the channel from now on, and did not before. -/
def Box.begin_ (b : Box) : Box := match b.items.back with
  | .missed :: _ => b
  | _ => { b with items := b.items.push .missed }
def Box.take (b : Box) : Option (Item × Box) := b.items.take.map fun (i, items) => (i, ⟨items, b.size - match i with | .message m => m.size | .missed => 0⟩)

/-- **Nothing goes away in silence:** either all is still there with the new one behind it, or whoever takes the next thing hears `missed` first. -/
theorem Box.add_keeps (b : Box) (most : Nat) (m : Received) :
    (b.add most m).toList = b.toList ++ [.message m] ∨ (b.add most m).toList = [.missed, .message m] := by
  unfold Box.add
  split
  · exact .inl (Row.push_toList ..)
  · exact .inr rfl
/-- **There is never more than `most`,** but for one message that is larger by itself. -/
theorem Box.add_size (b : Box) (most : Nat) (m : Received) : (b.add most m).size ≤ max most m.size := by
  unfold Box.add
  split <;> simp <;> omega
/-- **Whoever begins to hear a channel, also again, finds `missed` behind all that came before.** -/
theorem Box.begin_missed (b : Box) : ∃ before, b.begin_.toList = before ++ [.missed] ∧ (b.toList = before ∨ b.toList = before ++ [.missed]) := by
  obtain ⟨⟨front, back⟩, size⟩ := b
  rcases back with _ | ⟨_ | _, back⟩
  · exact ⟨_, Row.push_toList .., .inl rfl⟩
  · exact ⟨_, Row.push_toList .., .inl rfl⟩
  · exact ⟨front ++ back.reverse, by simp [begin_, toList, Row.toList], .inr (by simp [toList, Row.toList])⟩

end Tsunagi.redis
