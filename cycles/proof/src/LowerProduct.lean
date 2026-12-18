import LowerFactors

/-!
# Two truncated products and the 64-unit upper correction

The scale is 2^127. Each product keeps the high product and the high
halves of the two cross products. The low product is discarded.
-/
namespace Winding.Lower
open Real Shift

def limb : ℕ := 2 ^ 64

def trunc (a b : ℕ) : ℕ :=
  2 * (a / limb * (b / limb) + (a / limb * (b % limb)) / limb +
    (b / limb * (a % limb)) / limb)

/-- The three discarded pieces together cost less than six units. -/
theorem trunc_spec (a b : ℕ) :
    trunc a b * unitScale ≤ a * b ∧ a * b < (trunc a b + 6) * unitScale := by
  have hp : 0 < limb := by decide
  let r := a / limb * (b % limb)
  let s := b / limb * (a % limb)
  let t := a / limb * (b / limb)
  have hx : a * b = t * (limb * limb) + r * limb + s * limb + a % limb * (b % limb) := by
    calc
      _ = (limb * (a / limb) + a % limb) * (limb * (b / limb) + b % limb) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = _ := by unfold t r s; ring
  have hscale : limb * limb = 2 * unitScale := by decide
  have hl : trunc a b * unitScale = (t + r / limb + s / limb) * (limb * limb) := by
    rw [hscale]
    change 2 * (t + r / limb + s / limb) * unitScale = _
    ring
  have hh : (trunc a b + 6) * unitScale =
      (t + r / limb + s / limb + 3) * (limb * limb) := by
    rw [Nat.add_mul, hl, Nat.add_mul, hscale]
    ring
  have ht : a % limb * (b % limb) < limb * limb :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_lt a hp).le)
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b hp) hp)
  rw [hl, hh, hx]
  constructor
  · linarith only [Nat.mul_le_mul_right limb (Nat.div_mul_le_self r limb),
      Nat.mul_le_mul_right limb (Nat.div_mul_le_self s limb), Nat.zero_le (a % limb * (b % limb))]
  · linarith only [Nat.mul_lt_mul_of_pos_right (Nat.lt_div_mul_add (a := r) hp) hp,
      Nat.mul_lt_mul_of_pos_right (Nat.lt_div_mul_add (a := s) hp) hp, ht]

/-- A previous loss of e last-place units propagates to at most 2e+10
units on multiplication by another two-unit factor. -/
theorem product_bounds {a b : ℕ} {x y e : ℝ}
    (hx : x ≤ 2) (hy : y ≤ 2) (he : 0 ≤ e)
    (ha : (a : ℝ) ≤ unitScale * x ∧ (unitScale : ℝ) * x ≤ (a : ℝ) + e)
    (hb : (b : ℝ) ≤ unitScale * y ∧ (unitScale : ℝ) * y ≤ (b : ℝ) + 2) :
    (trunc a b : ℝ) ≤ unitScale * (x * y) ∧
      (unitScale : ℝ) * (x * y) ≤ (trunc a b : ℝ) + (2 * e + 10) := by
  have hscale : 0 < (unitScale : ℝ) := by exact_mod_cast (show 0 < unitScale by decide)
  obtain ⟨h₁, h₂⟩ := trunc_spec a b
  have hl : (trunc a b : ℝ) * unitScale ≤ (a : ℝ) * b := by exact_mod_cast h₁
  have hu : (a : ℝ) * b < ((trunc a b : ℝ) + 6) * unitScale := by exact_mod_cast h₂
  have hp : 0 ≤ (unitScale : ℝ) * x := (Nat.cast_nonneg a).trans ha.1
  have hq : 0 ≤ (unitScale : ℝ) * y := (Nat.cast_nonneg b).trans hb.1
  constructor
  · apply (mul_le_mul_iff_left₀ hscale).mp
    linarith only [hl, mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b) hp]
  · apply (mul_le_mul_iff_left₀ hscale).mp
    have ha' := ha.1.trans (mul_le_mul_of_nonneg_left hx hscale.le)
    have hy' := mul_le_mul_of_nonneg_left hy hscale.le
    linarith only [hu, ha', mul_le_mul_of_nonneg_right ha.2 hq,
      mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg a), mul_le_mul_of_nonneg_right hy' he]

/-- There is room for the added 64 units even on the last grid row. -/
theorem grid_margin {r : ℕ} (hr : r < qn) :
    (unitScale : ℝ) * grid Q r + 64 < 2 ^ 128 := by
  have hq := Qreal
  have hg := grid_pos Q r
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h₁ : (r : ℝ) + 1 ≤ Q := by rw [Qeq]; exact_mod_cast (show r + 1 ≤ qn by omega)
  have he : (Q : ℝ) * log (grid Q r) = r * log 2 := by
    rw [grid, log_rpow (by norm_num), Int.cast_natCast]
    field_simp
  have hl : log 2 ≤ (Q : ℝ) * log (2 / grid Q r) := by
    rw [log_div (by norm_num) hg.ne']
    linarith only [he, mul_le_mul_of_nonneg_right h₁ hlog.le]
  have hh : log (2 / grid Q r) ≤ 2 - grid Q r := by
    have hmul : (2 / grid Q r - 1) * grid Q r = 2 - grid Q r := by field_simp
    have hp : 0 ≤ 2 / grid Q r - 1 := sub_nonneg.mpr
      ((one_le_div hg).mpr (grid_range hr).2.le)
    apply le_trans (log_le_sub_one_of_pos (by positivity))
    have h := mul_le_mul_of_nonneg_left (grid_range hr).1 hp
    rw [mul_one, hmul] at h
    exact h
  have bound := hl.trans (mul_le_mul_of_nonneg_left hh hq.le)
  norm_num [Q, unitScale] at bound ⊢
  linarith only [bound, log_intervals.1]

#print axioms trunc_spec
#print axioms product_bounds
#print axioms grid_margin
end Winding.Lower
