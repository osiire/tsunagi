module
/-! Pieces of a page. What people wrote cannot become a part of the page itself: that is proved here. -/

@[expose] public section
namespace Tsunagi.http

/-- A piece of a page. What people wrote gets in only by `esc`. -/
structure Html where raw : String
instance : Append Html := ⟨fun a b => ⟨a.raw ++ b.raw⟩⟩
namespace Html

/-- For what stands in this program. -/
def fixed (s : String) : Html := ⟨s⟩
def all (l : List Html) : Html := ⟨String.join (l.map (·.raw))⟩

def escChar : Char → List Char
  | '<' => ['&', 'l', 't', ';'] | '>' => ['&', 'g', 't', ';'] | '&' => ['&', 'a', 'm', 'p', ';']
  | '"' => ['&', '#', '3', '4', ';'] | '\'' => ['&', '#', '3', '9', ';'] | c => [c]
def esc (s : String) : Html := ⟨String.ofList (s.toList.flatMap escChar)⟩

/-- **Whatever people write, it can neither begin a tag nor end a quoted value.** -/
theorem esc_safe (s : String) : ∀ c ∈ (esc s).raw.toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c h
  simp only [esc, String.toList_ofList, List.mem_flatMap] at h
  obtain ⟨a, _, h⟩ := h
  unfold escChar at h
  split at h <;> simp at h <;> first
    | (rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
    | (rcases h with rfl | rfl | rfl | rfl <;> decide)
    | (subst h; exact ⟨by assumption, by assumption, by assumption, by assumption⟩)

end Html
end Tsunagi.http
