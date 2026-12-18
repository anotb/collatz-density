import HistoryScan
import OrdinaryBounds

/-!
# Period and ordinary peak bounds using both preview tables

The numerical estimates and Farey step are the ones in ShiftPeriod.
Only the upper rate proof changes. The source for that rate need not
be on the cycle, but the final peak conclusion is on the cycle.
-/
namespace Winding.History
open Shift Real

variable {k z n : ℕ} {x a : ℕ → ℕ} {F : Table}

theorem period97 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48)
    (hv : Valid 16 F) (hm : Mixed 97 431166034846567 F) :
    431166034846567 ≤ k ∧ 683381996816440 ≤ clock k a ∧
    1114548031663007 ≤ k + clock k a ∧
    (k = 431166034846567 ∧ clock k a = 683381996816440 ∨ 483615324366283 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 98 < ordinary^[t] (x 0) := by
  obtain ⟨hl₂,hu₂,hl₃,hu₃⟩ := log_intervals
  have hlow : (83130157078217 : ℝ) * log 2 ≤ 52449289519716 * log 3 := by
    linarith only [hu₂, hl₃]
  have hcap : Cap 683381996816440 431166034846567 97 := by
    norm_num [Cap, excess]
    linarith only [hl₂, hu₃]
  have hprice : (2 : ℝ) ^ 98 *
      (683381996816440 * log 2 / 431166034846567 - log 3) ≤ 138 / 100 := by
    linarith only [hu₂, hl₃]
  have hhi : (clock k a : ℤ) * 431166034846567 ≤ (k : ℤ) * 683381996816440 :=
    mixed_rate C ho hnt hs (by decide) hcap (by decide) hv hm
  have hlo : (k : ℤ) * 83130157078217 < (clock k a : ℤ) * 52449289519716 :=
    lower_rate C (by decide) hlow
  obtain ⟨hk, hn, halt⟩ :=
    farey (by decide) (by decide) (by decide) (by decide) (by decide) hlo hhi
  refine ⟨by omega, by omega, by omega, by omega, Peak.ordinary_peak C ho ?_⟩
  apply Peak.peak_departure C (departure_floor C ho hnt hs) (by omega) (by decide) hhi
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat] using hprice

theorem ordinary97 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hs : SmallDescent 48)
    (hv : Valid 16 F) (hm : Mixed 97 431166034846567 F) :
    Ordinary.Bounds z n 1114548031663007 (2 ^ 98) 431166034846567 683381996816440 ∧
      (Ordinary.oddVisits z n = 431166034846567 ∧ n = 1114548031663007 ∨
        483615324366283 ≤ Ordinary.oddVisits z n) := by
  obtain ⟨k, x, a, C, ho, hnt, hodd, he, image⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨hk, ha, hp, halt, j, _, hj⟩ := period97 C ho hnt hs hv hm
  obtain ⟨t, ht, ht'⟩ := image j
  exact ⟨⟨by omega, ⟨t, ht, by rw [ht']; exact hj⟩, by omega, by omega⟩, by omega⟩

#print axioms period97
#print axioms ordinary97
end Winding.History
