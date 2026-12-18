import ShiftPacking

/-!
# The floor extends to incoming paths

A selected source may lie before the cycle. A positive input whose
orbit eventually stays above the floor is itself above the floor,
provided the original small-input descent check holds.
-/
namespace Winding.History
open Shift

def High (z : ℕ) : Prop := ∀ j, 2^48 ≤ shortcut^[j] z

theorem unit_forward {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    shortcut^[j] z % 3 ≠ 0 := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply', shortcut]
    split <;> omega

private theorem positive {z : ℕ} (hz : 0 < z) (j : ℕ) :
    0 < shortcut^[j] z := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply', shortcut]
    split <;> omega

private theorem reaches_one (hs : SmallDescent 48) {z : ℕ} (hz : 0 < z)
    (h : z < 2^48) : ∃ i, shortcut^[i] z = 1 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases he : z = 1
    · exact ⟨0, he⟩
    have hd : ∃ j, shortcut^[j] z < z := by
      by_cases h0 : z % 2 = 0
      · exact ⟨1, by rw [Function.iterate_one, shortcut, ite_eq_left h0]; omega⟩
      exact hs z (by omega) h (by omega)
    obtain ⟨j, hj⟩ := hd
    obtain ⟨i, hi⟩ := ih _ hj (positive hz j) (hj.trans h)
    exact ⟨i+j, by rw [Function.iterate_add_apply, hi]⟩

private theorem from_one (n : ℕ) : shortcut^[n] 1 = 1 ∨ shortcut^[n] 1 = 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

theorem high_forward {z : ℕ} (hz : High z) (j : ℕ) : High (shortcut^[j] z) := by
  intro i
  rw [← Function.iterate_add_apply]
  exact hz (i+j)

theorem high_before (hs : SmallDescent 48) {z w i : ℕ} (hz : z % 3 ≠ 0)
    (he : shortcut^[i] z = w) (hw : High w) : High z := by
  intro j
  by_contra! h
  obtain ⟨t, ht⟩ := reaches_one hs (positive (by omega : 0 < z) j) h
  have h₁ := hw (t+j)
  rw [← he, ← Function.iterate_add_apply, Nat.add_comm (t+j) i,
    Function.iterate_add_apply, Function.iterate_add_apply, ht] at h₁
  have h₂ := from_one i
  omega

theorem cycle_high {k : ℕ} {x a : ℕ → ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48) :
    High (x 0) := by
  intro j
  obtain ⟨i, hi, d, he⟩ := orbit_shape C ho j
  rw [he]
  exact (departure_floor C ho hnt hs i hi).trans (Nat.le_mul_of_pos_left _ (by positivity))

#print axioms unit_forward
#print axioms high_before
#print axioms cycle_high
end Winding.History
