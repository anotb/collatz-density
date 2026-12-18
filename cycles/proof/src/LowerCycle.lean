import LowerWitness
import ShiftBlocks

/-!
# Two finite tests excluding an odd traversal of ordinary height at most 2^100

The small-input and grid checks are separate propositions. Neither refers
to a cycle. Their quantifiers are bounded natural numbers.
-/

namespace Winding.Lower
open Shift

/-- The odd inputs of the independent 48-bit descent run. -/
def SmallCheck : Prop :=
  ∀ z : ℕ, 1 < z → z < 2 ^ 48 → z % 2 = 1 → ∃ t ≤ 744, shortcut^[t] z < z

/-- The eight weak, upward-rounded twelve-step blocks, with a large-credit
exit and with low-word truncation of the state. -/
def Survivor (u d e : ℕ) : Prop :=
  Ticket u d e ∧ 32 * cost u d e ≤ upfront d ∧
  DeviceKeep 2048 (start u d e) (credit d (cost u d e)) 8

def ClearRow (u : ℕ) : Prop :=
  ∀ d ≤ 50, ∀ e < slots d, Survivor u d e →
    ∃ t ≤ 100000, shortcut^[t] (start u d e) < 2 ^ 48

/-- For each row provide a correctly rounded unsigned 128-bit grid
numerator and check descent of the starts retained in that row. -/
def GridCheck : Prop := ∀ r < qn, ∃ u < 2 ^ 128, Encloses r u ∧ ClearRow u

theorem small_descent (h : SmallCheck) : SmallDescent 48 := by
  intro z hz hi ho
  obtain ⟨t, _, ht⟩ := h z hz hi ho
  exact ⟨t, ht⟩

theorem survivor_of_virtual {u d e : ℕ} (ht : Ticket u d e)
    (hv : Virtual d (cost u d e) (start u d e)) : Survivor u d e := by
  have hc : Credit 2048 (start u d e) (credit d (cost u d e)) 96 := hv.2
  exact ⟨ht, hv.1, device_keep hc (by decide) (by decide)⟩

/-- The reduction also identifies a failing row if a bounded cycle exists.
Every valid enclosure in the row has a surviving start which stays high. -/
theorem failing_row {k : ℕ} {x a : ℕ → ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hnt : ∃ i < k, 1 < x i)
    (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100) (hsmall : SmallCheck) :
    ∃ r < qn, ∃ d ≤ 50, ∀ u : ℕ, Encloses r u →
      ∃ e < slots d, Survivor u d e ∧ ∀ t : ℕ, 2 ^ 48 ≤ shortcut^[t] (start u d e) := by
  obtain ⟨i, _, high, r, hr, d, hd, hall⟩ :=
    witness C ho (departure_floor C ho hnt (small_descent hsmall)) peak
  refine ⟨r, hr, d, hd, ?_⟩
  intro u hu
  obtain ⟨e, he, hstart, ht, hv⟩ := hall u hu
  rw [← hstart] at hv high
  exact ⟨e, he, survivor_of_virtual ht hv, high⟩

theorem peak100 {k : ℕ} {x a : ℕ → ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hnt : ∃ i < k, 1 < x i)
    (hsmall : SmallCheck) (hgrid : GridCheck) :
    ∃ i < k, 2 ^ 100 < 3 * x i + 1 := by
  by_contra! h
  obtain ⟨r, hr, d, hd, hw⟩ := failing_row C ho hnt h hsmall
  obtain ⟨u, _, hu, clear⟩ := hgrid r hr
  obtain ⟨e, he, hs, high⟩ := hw u hu
  obtain ⟨t, _, ht⟩ := clear d hd e he hs
  exact ht.not_ge (high t)

#print axioms small_descent
#print axioms survivor_of_virtual
#print axioms failing_row
#print axioms peak100
end Winding.Lower
