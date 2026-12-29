module
/-! Numbers of two and four bytes, the largest byte first, as most protocols have them, and that they are read as they were written, whatever stands before and behind them. -/

@[expose] public section
namespace Tsunagi.big

def number2 (n : Nat) : ByteArray := ⟨#[.ofNat (n / 256), .ofNat n]⟩
def number4 (n : Nat) : ByteArray := ⟨#[.ofNat (n / 16777216), .ofNat (n / 65536), .ofNat (n / 256), .ofNat n]⟩
def number2At (b : ByteArray) (i : Nat) : Nat := 256 * b[i]!.toNat + b[i + 1]!.toNat
def number4At (b : ByteArray) (i : Nat) : Nat := 16777216 * b[i]!.toNat + 65536 * b[i + 1]!.toNat + 256 * b[i + 2]!.toNat + b[i + 3]!.toNat

theorem at_append (a b : ByteArray) (i : Nat) (h : i < b.size) : (a ++ b)[a.size + i]! = b[i]! := by
  rw [getElem!_pos (a ++ b) _ (by simp [ByteArray.size_append]; omega), getElem!_pos b i h, ByteArray.getElem_append_right (by omega)]
  simp
theorem at_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) _ (by simp [ByteArray.size_append]; omega), getElem!_pos a i h, ByteArray.getElem_append_left h]

theorem middle (a b c : ByteArray) (i j : Nat) (hi : i = a.size) (hj : j = a.size + b.size) : (a ++ (b ++ c)).extract i j = b := by
  have e : a.extract a.size (a.size + b.size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [← ByteArray.append_assoc, ByteArray.extract_append]
  simp [hi, hj, ByteArray.size_append, ByteArray.extract_append, e]

theorem number4_read (n : Nat) (h : n < 4294967296) (a b : ByteArray) : number4At (a ++ (number4 n ++ b)) a.size = n := by
  have at_ (i : Nat) (hi : i < 4) : (a ++ (number4 n ++ b))[a.size + i]! = (number4 n)[i]! := by
    have : (number4 n).size = 4 := rfl
    rw [at_append _ _ _ (by simp [ByteArray.size_append]; omega), at_left _ _ _ (by omega)]
  have h0 := at_ 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [number4At, h0, at_ 1 (by omega), at_ 2 (by omega), at_ 3 (by omega)]
  show 16777216 * (UInt8.ofNat (n / 16777216)).toNat + 65536 * (UInt8.ofNat (n / 65536)).toNat + 256 * (UInt8.ofNat (n / 256)).toNat + (UInt8.ofNat n).toNat = n
  simp only [UInt8.toNat_ofNat']
  omega

end Tsunagi.big
