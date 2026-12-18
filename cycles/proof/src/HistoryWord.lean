import HistoryGrid

/-!
# Lifting an integer history certificate

A lookup witness contains a length s, s low bits of a competitor,
and its residue modulo three. Strictly fewer odd steps make the
matching congruence independent of the actual source's ternary digit.
-/
namespace Winding.History
open Shift

structure Trace where
  len : ℕ
  bits : ℕ
  trit : ℕ

def Match (L r : ℕ) (a : Trace) : Prop :=
  a.len ≤ L ∧ a.bits < 2^a.len ∧ 1 ≤ a.trit ∧ a.trit ≤ 2 ∧
  oddCount a.bits a.len < oddCount r L ∧
  offset r L ≡ 2^(L-a.len) *
    (coeff a.bits a.len * a.trit + offset a.bits a.len) [MOD 3 * coeff a.bits a.len]

def weight (L : ℕ) (a : Trace) : ℕ :=
  2^(L-a.len) * (2 * offset a.bits a.len + 3 * coeff a.bits a.len)

variable {L z r y s w : ℕ} {a : Trace}

theorem low_word (h : z % 2^L = r) :
    coeff z L = coeff r L ∧ offset z L = offset r L ∧ oddCount z L = oddCount r L := by
  have hx := residue z L L le_rfl
  rw [h] at hx
  exact ⟨hx.1, hx.2, Nat.pow_right_injective (by decide : 1 < 3) hx.1⟩

private theorem powers_coprime (i j : ℕ) : (2^i).Coprime (3^j) :=
  ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j

private theorem binary_word (hr : r < 2^s) (he : 2^s*w = coeff r s*y + offset r s) :
    y % 2^s = r := by
  have hb : 2^s * shortcut^[s] r = coeff r s * r + offset r s := affine r s
  have hc : coeff r s*y + offset r s ≡ coeff r s*r + offset r s [MOD 2^s] := by
    rw [← he, ← hb]
    exact (dvd_mul_right _ w).modEq_zero_nat.trans (dvd_mul_right _ _).zero_modEq_nat
  have h : y ≡ r [MOD 2^s] :=
    Nat.ModEq.cancel_left_of_coprime (powers_coprime s (oddCount r s))
      (Nat.ModEq.add_right_cancel' _ hc)
  exact Eq.trans h (Nat.mod_eq_of_lt hr)

/-- The congruence is evaluated at the stored residue alone. -/
theorem trit_free (hz : z % 2^L = r) (hm : Match L r a) :
    2^a.len * shortcut^[L] z ≡ coeff a.bits a.len * a.trit + offset a.bits a.len
      [MOD 3 * coeff a.bits a.len] := by
  obtain ⟨hp,hc,_⟩ := low_word hz
  obtain ⟨hs,_,_,_,ht,he⟩ := hm
  have hd : 3 * coeff a.bits a.len ∣ coeff r L := by
    unfold coeff
    rw [← pow_succ']
    exact pow_dvd_pow 3 ht
  have hb : 2^L * shortcut^[L] z = coeff r L * z + offset r L := by
    rw [← hp, ← hc]
    exact affine z L
  have hm' : 2^(L-a.len) * (2^a.len * shortcut^[L] z) ≡ offset r L
      [MOD 3 * coeff a.bits a.len] := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs, hb]
    simpa only [zero_add] using ((dvd_mul_of_dvd_left hd z).modEq_zero_nat.add_right (offset r L))
  have hg : (3 * coeff a.bits a.len).Coprime (2^(L-a.len)) := by
    unfold coeff
    rw [← pow_succ']
    exact (powers_coprime _ _).symm
  exact Nat.ModEq.cancel_left_of_coprime hg (hm'.trans he)

private theorem large_target (hL : L ≤ 24) (hm : Match L r a) (hw : 2^48 ≤ w) :
    coeff a.bits a.len * a.trit + offset a.bits a.len ≤ 2^a.len * w := by
  obtain ⟨hp,hc⟩ := word_bounds a.bits a.len
  have hc' := (Nat.le_add_right _ _).trans hc
  have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (hm.1.trans hL)
  have hu := Nat.mul_le_mul_left (coeff a.bits a.len) hm.2.2.2.1
  have hw' := Nat.le_mul_of_pos_left w (by positivity : 0 < (2:ℕ)^a.len)
  omega

/-- A valid stored witness lifts to an actual unit input and an exact
path into the desired endpoint, for every sufficiently high lift. -/
theorem lift_history (hL : L ≤ 24) (hz : z % 2^L = r) (hm : Match L r a)
    (hw : 2^48 ≤ shortcut^[L] z) :
    ∃ y, y%3 ≠ 0 ∧ shortcut^[a.len] y = shortcut^[L] z ∧
      coeff y a.len = coeff a.bits a.len ∧ offset y a.len = offset a.bits a.len ∧
      oddCount y a.len < oddCount z L := by
  have hle := large_target hL hm hw
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hle).mp (trit_free hz hm).symm
  let y := a.trit + 3*b
  have he : 2^a.len * shortcut^[L] z = coeff a.bits a.len * y + offset a.bits a.len := by
    rw [← Nat.sub_add_cancel hle, hb]
    unfold y
    ring
  have hy : y%3 ≠ 0 := by
    have h₁ := hm.2.2.1
    have h₂ := hm.2.2.2.1
    unfold y
    omega
  obtain ⟨hp,hc,ht⟩ := low_word (binary_word hm.2.1 he)
  refine ⟨y,hy,?_,hp,hc,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^a.len)
    rw [he, ← hp, ← hc]
    exact affine y a.len
  · rw [ht, (low_word hz).2.2]
    exact hm.2.2.2.2.1

#print axioms low_word
#print axioms trit_free
#print axioms lift_history
end Winding.History
