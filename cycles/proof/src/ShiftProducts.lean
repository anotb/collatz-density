import ShiftScan

/-!
# Error in the three- and four-factor grid products

All limbs and mantissas are natural numbers. An exact factor is represented
by a 127-bit scaled lower approximation with absolute error at most two.
The folded product is low by less than 52 units, uniformly in the residue.
-/

namespace Winding.Shift
open Real

private abbrev limb : ℕ := 2 ^ 64
private abbrev scale : ℕ := 2 ^ 127

/-- The product keeps the high/high term and the two truncated cross terms. -/
def product (a b : ℕ) : ℕ :=
  2 * ((a / limb) * (b / limb) +
    ((a / limb) * (b % limb)) / limb + ((b / limb) * (a % limb)) / limb)

/-- The discarded low/low term and the two cross-term remainders cost
strictly less than six units at scale 2^127. -/
theorem product_bounds (a b : ℕ) :
    product a b * scale ≤ a * b ∧ a * b < (product a b + 6) * scale := by
  let x := a / limb
  let y := b / limb
  let u := a % limb
  let v := b % limb
  have hx : limb * x + u = a := Nat.div_add_mod a limb
  have hy : limb * y + v = b := Nat.div_add_mod b limb
  have hh : 2 * scale = limb * limb := by decide
  have he : a * b = product a b * scale +
      ((x * v) % limb + (y * u) % limb) * limb + u * v := by
    calc
      _ = (limb * x + u) * (limb * y + v) := by rw [hx, hy]
      _ = (x * y) * (limb * limb) + (x * v + y * u) * limb + u * v := by ring
      _ = (x * y) * (limb * limb) + ((limb * (x * v / limb) + x * v % limb) +
          (limb * (y * u / limb) + y * u % limb)) * limb + u * v := by
        rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = _ := by
        change _ = 2 * (x * y + x * v / limb + y * u / limb) * scale +
          (x * v % limb + y * u % limb) * limb + u * v
        rw [mul_comm 2, mul_assoc _ 2 scale, hh]
        ring
  have h₁ := Nat.mod_lt (x * v) (by decide : 0 < limb)
  have h₂ := Nat.mod_lt (y * u) (by decide : 0 < limb)
  have hu : u < limb := Nat.mod_lt _ (by decide)
  have hv : v < limb := Nat.mod_lt _ (by decide)
  have huv := Nat.mul_le_mul hu.le hv.le
  rw [he]
  unfold limb scale at *
  omega

/-- Individual table-entry contract. -/
def Factor (q r a : ℕ) : Prop :=
  (a : ℝ) ≤ (scale : ℝ) * grid q r ∧
  (scale : ℝ) * grid q r ≤ (a : ℝ) + 2

/-- Relative error scaled by 2^127. -/
private def Approx (q r a e : ℕ) : Prop :=
  (a : ℝ) ≤ (scale : ℝ) * grid q r ∧
  (scale : ℝ) * grid q r - a ≤ (e : ℝ) * grid q r

private theorem grid_one (q r : ℕ) : 1 ≤ grid q r := by
  unfold grid
  exact one_le_rpow (by norm_num) (by positivity)

private theorem factor_approx {q r a : ℕ} (ha : Factor q r a) : Approx q r a 2 := by
  refine ⟨ha.1, ?_⟩
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
  linarith only [ha.2, grid_one q r]

private theorem approx_mul {q r s a b e f : ℕ} (ha : Approx q r a e) (hb : Approx q s b f) :
    Approx q (r + s) (product a b) (e + f + 6) := by
  have hD : 0 < (scale : ℝ) := by unfold scale; positivity
  have hα := grid_pos (q : ℤ) (r : ℤ)
  have hβ := grid_pos (q : ℤ) (s : ℤ)
  have hαβ := one_le_mul_of_one_le_of_one_le (grid_one q r) (grid_one q s)
  have hlo : (product a b : ℝ) * scale ≤ (a : ℝ) * b :=
    by exact_mod_cast (product_bounds a b).1
  have hhi : (a : ℝ) * b < ((product a b : ℝ) + 6) * scale :=
    by exact_mod_cast (product_bounds a b).2
  unfold Approx
  rw [Nat.cast_add, grid_mul]
  constructor
  · apply (mul_le_mul_iff_left₀ hD).mp
    exact hlo.trans ((mul_le_mul ha.1 hb.1 (by positivity) (by positivity)).trans_eq (by ring))
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    apply (mul_le_mul_iff_left₀ hD).mp
    have he := mul_le_mul_of_nonneg_right ha.2 (mul_pos hD hβ).le
    have hf := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) a)
    have hg := mul_le_mul_of_nonneg_right ha.1
      (show 0 ≤ (f : ℝ) * grid q s by positivity)
    linarith only [he, hf, hg, hhi, mul_le_mul_of_nonneg_left hαβ hD.le]

private theorem space {q r : ℕ} (hq : q ≤ 2 ^ 56) (hr : r < q) :
    (scale : ℝ) * grid q r + 64 < 2 ^ 128 := by
  let g := grid q r
  have hg : 0 < g := grid_pos _ _
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
  have hq' : (q : ℝ) ≤ 2 ^ 56 := by exact_mod_cast hq
  have hlog : log (2 / g) = ((q : ℝ) - r) * log 2 / q := by
    rw [log_div (by norm_num) hg.ne']
    unfold g grid
    rw [log_rpow (by norm_num), Int.cast_natCast, Int.cast_natCast]
    field_simp
  have ht := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hg)
  rw [hlog, show 2 / g - 1 = (2 - g) / g by field_simp,
    div_le_div_iff₀ hqr hg] at ht
  have hgap : (1 : ℝ) / 2 < (2 - g) * q := by
    calc
      (1 : ℝ) / 2 < log 2 := by linarith only [log_intervals.1]
      _ ≤ ((q : ℝ) - r) * log 2 * g := by
        have h := one_le_mul_of_one_le_of_one_le
          (show 1 ≤ (q : ℝ) - r by linarith only [hr']) (grid_one q r)
        have hl := mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1 : ℝ) < 2)).le
        unfold g
        linarith only [hl]
      _ ≤ _ := ht
  have hd : 0 ≤ 2 - g := by
    exact (pos_of_mul_pos_left ((by norm_num : (0 : ℝ) < 1 / 2).trans hgap) hqr.le).le
  have h := hgap.trans_le (mul_le_mul_of_nonneg_left hq' hd)
  change (((2 : ℕ) ^ 127 : ℕ) : ℝ) * g + 64 < 2 ^ 128
  push_cast
  linarith only [h]

private theorem finish {q r a e : ℕ} (hq : q ≤ 2 ^ 56) (hr : r < q)
    (he : e ≤ 26) (ha : Approx q r a e) :
    (scale : ℝ) * grid q r - a < 52 ∧ Mantissa q r (a + 64) ∧ a + 64 < 2 ^ 128 := by
  have hs := space hq hr
  have hp : 0 < (scale : ℝ) := by unfold scale; positivity
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hg : grid q r < 2 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    have heq : (scale : ℝ) * 2 = 2 ^ 128 := by norm_num [scale]
    linarith only [hs, heq]
  have hδ : (scale : ℝ) * grid q r - a < 52 := by
    have he' : (e : ℝ) ≤ 26 := by exact_mod_cast he
    have h := mul_le_mul_of_nonneg_right he' (grid_pos q r).le
    linarith only [ha.2, h, hg]
  have hpow : ((scale : ℝ) * grid q r) ^ q = 2 ^ (127 * q + r) := by
    unfold scale grid
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, Int.cast_natCast, Int.cast_natCast,
      ← rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ hq'.ne', rpow_natCast, pow_add]
  refine ⟨hδ, ?_, ?_⟩
  · unfold Mantissa
    rw [Nat.add_sub_cancel]
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) ha.1 q
    have hu := pow_le_pow_left₀ (mul_pos hp (grid_pos q r)).le
      (show (scale : ℝ) * grid q r ≤ (a : ℝ) + 64 by linarith only [hδ]) q
    rw [hpow] at hl hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · have hu : (a : ℝ) + 64 < 2 ^ 128 := by linarith only [ha.1, hs]
    exact_mod_cast hu

theorem three_factors {q i j k a b c : ℕ} (hq : q ≤ 2 ^ 56) (hr : i + j + k < q)
    (ha : Factor q i a) (hb : Factor q j b) (hc : Factor q k c) :
    let v := product (product a b) c
    (scale : ℝ) * grid q (i + j + k : ℕ) - v < 52 ∧
      Mantissa q (i + j + k) (v + 64) ∧ v + 64 < 2 ^ 128 := by
  have h := approx_mul (approx_mul (factor_approx ha) (factor_approx hb)) (factor_approx hc)
  exact finish hq hr (by decide) h

theorem four_factors {q i j k l a b c d : ℕ} (hq : q ≤ 2 ^ 56)
    (hr : i + j + k + l < q) (ha : Factor q i a) (hb : Factor q j b)
    (hc : Factor q k c) (hd : Factor q l d) :
    let v := product (product (product a b) c) d
    (scale : ℝ) * grid q (i + j + k + l : ℕ) - v < 52 ∧
      Mantissa q (i + j + k + l) (v + 64) ∧ v + 64 < 2 ^ 128 := by
  have h := approx_mul (approx_mul (factor_approx ha) (factor_approx hb)) (factor_approx hc)
  exact finish hq hr (by decide) (approx_mul h (factor_approx hd))

#print axioms product_bounds
#print axioms three_factors
#print axioms four_factors
end Winding.Shift
