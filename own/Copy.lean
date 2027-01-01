module
/-! What a program may say about who owns something. -/
public section
namespace Tsunagi
universe u
/-- The same value. Where a cell is changed in its place, it says that a copy is meant: all arrays in `x` are copied each time. -/
@[noinline] def copy {α : Type u} (x : α) : α := x
@[simp] theorem copy_eq {α : Type u} (x : α) : copy x = x := by simp [copy]
end Tsunagi
