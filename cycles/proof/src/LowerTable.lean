import LowerProduct
import LowerOrdinary

/-!
# From a three-column grid certificate to ordinary cycles

The two finite checks in table_ordinary use no real-number arithmetic.
The table certificate is shared across all rows. No powers raised to
the full grid denominator are needed in the certificate.
-/

namespace Winding.Lower
open Shift

def column (r c : ℕ) : ℕ := (r / radix ^ c) % radix
def part (r c : ℕ) : ℕ := column r c * radix ^ c
def row (A : Factors) (r : ℕ) : ℕ :=
  trunc (trunc (A 0 (column r 0)) (A 1 (column r 1))) (A 2 (column r 2)) + 64

theorem part_sum {r : ℕ} (hr : r < qn) : part r 0 + part r 1 + part r 2 = r := by
  unfold qn at hr
  norm_num [part, column, radix]
  omega

private theorem part_bound {A : Factors} (h : TableValid A) {r : ℕ} (hr : r < qn)
    {c : ℕ} (hc : c < 3) :
    part r c < qn ∧
    ((A c (column r c) : ℝ) ≤ unitScale * grid Q (part r c) ∧
      (unitScale : ℝ) * grid Q (part r c) ≤ (A c (column r c) : ℝ) + 2) := by
  have hpart : part r c < qn := by
    exact lt_of_le_of_lt
      ((Nat.mul_le_mul_right _ (Nat.mod_le (r / radix ^ c) radix)).trans
        (Nat.div_mul_le_self r (radix ^ c))) hr
  exact ⟨hpart, factor_bounds h hc (Nat.mod_lt _ (by decide : 0 < radix)) hpart⟩

/-- The intermediate product loses at most 14 units. The final loss
is at most 38, so the 64-unit correction is sufficient. -/
theorem row_bounds {A : Factors} (h : TableValid A) {r : ℕ} (hr : r < qn) :
    (unitScale : ℝ) * grid Q r ≤ row A r ∧
      (row A r : ℝ) ≤ unitScale * grid Q r + 64 := by
  obtain ⟨h₀, a⟩ := part_bound h hr (show 0 < 3 by decide)
  obtain ⟨h₁, b⟩ := part_bound h hr (show 1 < 3 by decide)
  obtain ⟨h₂, c⟩ := part_bound h hr (show 2 < 3 by decide)
  have hs := part_sum hr
  have h₃ : part r 0 + part r 1 < qn := by omega
  have hstep := product_bounds (grid_range h₀).2.le (grid_range h₁).2.le
    (by norm_num : (0 : ℝ) ≤ 2) a b
  rw [← grid_mul, ← Nat.cast_add] at hstep
  have hfinish := product_bounds (grid_range h₃).2.le (grid_range h₂).2.le
    (by norm_num : (0 : ℝ) ≤ 2 * 2 + 10) hstep c
  rw [← grid_mul, ← Nat.cast_add, hs] at hfinish
  rw [row, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · linarith only [hfinish.2]
  · linarith only [hfinish.1]

theorem row_fits {A : Factors} (h : TableValid A) {r : ℕ} (hr : r < qn) :
    2 ^ 127 ≤ row A r ∧ row A r < 2 ^ 128 := by
  obtain ⟨hlo, hhi⟩ := row_bounds h hr
  have hh := mul_le_mul_of_nonneg_left (grid_range hr).1 (Nat.cast_nonneg (α := ℝ) unitScale)
  rw [mul_one] at hh
  have hl := hh.trans hlo
  unfold unitScale at hl
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hhi.trans_lt (grid_margin hr)⟩

theorem row_encloses {A : Factors} (h : TableValid A) {r : ℕ} (hr : r < qn) :
    Encloses r (row A r) := by
  obtain ⟨hlo, hhi⟩ := row_bounds h hr
  have hp : ((unitScale : ℝ) * grid Q r) ^ qn = 2 ^ (127 * qn + r) := by
    rw [mul_pow, ← grid_pow, show (r : ℤ) * qn = Q * r by rw [Qeq, mul_comm],
      grid_pow, grid_q Qpos, unitScale, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, pow_add]
  have hg : (0 : ℝ) ≤ unitScale * grid Q r :=
    mul_nonneg (Nat.cast_nonneg _) (grid_pos _ _).le
  have hsub : (((row A r - 64 : ℕ) : ℝ)) ≤ unitScale * grid Q r := by
    rw [Nat.cast_sub (le_trans (by decide : 64 ≤ (2 : ℕ) ^ 127) (row_fits h hr).1),
      Nat.cast_ofNat]
    linarith only [hhi]
  have hl := (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub qn).trans_eq hp
  have hu := hp.symm.trans_le (pow_le_pow_left₀ hg hlo qn)
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- This is the version of the finite check for the stored three-column table. -/
def TableCheck (A : Factors) : Prop :=
  TableValid A ∧ ∀ r < qn, ClearRow (row A r)

theorem table_grid {A : Factors} (h : TableCheck A) : GridCheck :=
  fun r hr => ⟨row A r, (row_fits h.1 hr).2, row_encloses h.1 hr, h.2 r hr⟩

theorem table_ordinary {A : Factors} (hsmall : SmallCheck) (hgrid : TableCheck A)
    {z n : ℕ} (hz : 0 < z) (hn : 0 < n) (hreturn : ordinary^[n] z = z)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2 ^ 100) : z = 1 ∨ z = 2 ∨ z = 4 :=
  bounded_ordinary hsmall (table_grid hgrid) hz hn hreturn hmax

#print axioms row_bounds
#print axioms row_fits
#print axioms row_encloses
#print axioms table_grid
#print axioms table_ordinary
end Winding.Lower
