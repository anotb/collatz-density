import ShiftRotation

/-!
# The lower rational grid at ordinary height 2^100

An integer excess on every nonempty prefix gives a lower bound on
the affine correction of that prefix. We work with the shifted height
of x - 1 and the unshifted integer recurrence for x.
-/

noncomputable section
namespace Winding.Lower
open Real Shift

def P : ℤ := 83130157078217
def Q : ℤ := 52449289519716
def G : ℝ := 35 / 2 ^ 100
def eps : ℝ := 1 / 2 ^ 18
def height (x : ℕ) : ℤ := ⌊(Q : ℝ) * log ((x : ℝ) - 1) / log 2⌋
def edge (x : ℕ) : ℝ := grid Q (height x + 1 - Q)
def Rising (z : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → height z + 1 + P * (oddCount z j : ℤ) ≤
    height (shortcut^[j] z) + Q * (j : ℤ)

theorem Qpos : 0 < Q := by decide
theorem Qreal : 0 < (Q : ℝ) := by exact_mod_cast Qpos
theorem Gpos : 0 < G := by unfold G; positivity

theorem drift : (P : ℝ) * log 2 < Q * log 3 ∧
    (Q : ℝ) * log 3 - P * log 2 < Q * G := by
  obtain ⟨hl, hu, hl', hu'⟩ := log_intervals
  norm_num [P, Q, G]
  constructor
  · linarith only [hu, hl']
  · linarith only [hl, hu']

theorem edge_pos (z : ℕ) : 0 < edge z := rpow_pos_of_pos (by norm_num) _

theorem edge_log (z : ℕ) : (Q : ℝ) * log (2 * edge z) =
    ((height z : ℝ) + 1) * log 2 := by
  have hq := Qreal
  rw [log_mul (by norm_num) (edge_pos z).ne']
  unfold edge grid
  rw [log_rpow (by norm_num), Int.cast_sub, Int.cast_add, Int.cast_one]
  field_simp
  ring

theorem edge_lt {z y : ℕ} (hz : z = 2 * y + 1) (hy : 0 < y) : (y : ℝ) < edge z := by
  have h := Int.lt_floor_add_one ((Q : ℝ) * log ((z : ℝ) - 1) / log 2)
  have hp : 0 < log 2 := log_pos (by norm_num)
  change _ < (height z : ℝ) + 1 at h
  rw [div_lt_iff₀ hp, ← edge_log] at h
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  rw [show (z : ℝ) - 1 = 2 * y by rw [hz]; push_cast; ring] at h
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    ((log_lt_log_iff (by positivity) (mul_pos (by norm_num) (edge_pos z))).mp
      ((mul_lt_mul_iff_right₀ Qreal).mp h))

/-- The logarithmic inequality is used once per prefix, without an
accumulated rounding loss. -/
theorem lower_affine {z j : ℕ} (rise : Rising z) (hj : 0 < j)
    (hlarge : 2 ^ 48 ≤ shortcut^[j] z) :
    2 * (3 : ℝ) ^ oddCount z j * (edge z - oddCount z j * (G * edge z)) ≤
    2 ^ j * ((shortcut^[j] z : ℝ) - 1) := by
  let w := shortcut^[j] z
  let m := oddCount z j
  have hw : 0 < (w : ℝ) - 1 := sub_pos.mpr (by
    have : 1 < w := by unfold w; omega
    exact_mod_cast this)
  have hq := Qreal
  have hp := edge_pos z
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hr : (height z : ℝ) + 1 + (P : ℝ) * m ≤ (height w : ℝ) + Q * j := by
    exact_mod_cast rise j hj
  have hc : (height w : ℝ) * log 2 ≤ Q * log ((w : ℝ) - 1) :=
    (le_div_iff₀ h₂).mp (Int.floor_le _)
  have hh := mul_le_mul_of_nonneg_right hr h₂.le
  have hd := mul_le_mul_of_nonneg_right drift.2.le (Nat.cast_nonneg (α := ℝ) m)
  let r := ((2 : ℝ) ^ j * ((w : ℝ) - 1)) / ((2 * edge z) * 3 ^ m)
  have hrp : 0 < r := by unfold r; positivity
  have hl : -(m : ℝ) * G ≤ log r := by
    unfold r
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hw.ne',
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [hh, hc, edge_log z, hd]
  have hle : 1 - m * G ≤ r := by linarith only [hl, log_le_sub_one_of_pos hrp]
  have hprod := (le_div_iff₀ (by positivity : 0 < (2 * edge z) * 3 ^ m)).mp hle
  change 2 * (3 : ℝ) ^ m * (edge z - m * (G * edge z)) ≤ 2 ^ j * ((w : ℝ) - 1)
  linarith only [hprod]

theorem oddCount_le (z j : ℕ) : oddCount z j ≤ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [oddCount_succ]; omega

/-- Integer price at a rounded grid point, before taking a uniform bound
on the odd count. The offset is the nonnegative affine numerator. -/
theorem price {z y f j : ℕ} {Z : ℝ}
    (rise : Rising z) (hj : 0 < j) (hlarge : 2 ^ 48 ≤ shortcut^[j] z)
    (hz : z = 2 * y + 1) (hf : (f : ℝ) ≤ 128 * (edge z - y + eps))
    (hZ : G * edge z ≤ Z) :
    (f : ℝ) * 3 ^ oddCount z j + 64 * 2 ^ j ≤
      64 * (3 ^ oddCount z j + offset z j) +
      128 * (oddCount z j * Z + eps) * 3 ^ oddCount z j := by
  have ha : (2 : ℝ) ^ j * shortcut^[j] z = 3 ^ oddCount z j * (z : ℝ) + offset z j := by
    exact_mod_cast affine z j
  have hz' : (z : ℝ) = 2 * y + 1 := by exact_mod_cast hz
  rw [hz'] at ha
  have hpow : 0 ≤ (3 : ℝ) ^ oddCount z j := by positivity
  have hp := mul_le_mul_of_nonneg_right hf hpow
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α := ℝ) (oddCount z j))) hpow
  linarith only [ha, hp, hc, lower_affine rise hj hlarge]

#print axioms drift
#print axioms edge_lt
#print axioms lower_affine
#print axioms price
end Winding.Lower

namespace Winding.Lower
open Real Shift

theorem edge_gap {z y : ℕ} (hz : z = 2 * y + 1) (rise : Rising z)
    (high : ∀ j, 2 ^ 48 ≤ shortcut^[j] z) :
    edge z - y ≤ ((y % 2 : ℕ) : ℝ) / 3 + G * edge z := by
  have ho : z % 2 = 1 := by omega
  have he : shortcut z = 3 * y + 2 := by
    have ha := shortcut_eq z
    rw [ho, pow_one] at ha
    omega
  by_cases h : y % 2 = 0
  · have hh : shortcut z % 2 = 0 := by omega
    have htwo : 2 * shortcut^[2] z = 3 * y + 2 := by
      change 2 * shortcut (shortcut z) = _
      rw [shortcut_eq, hh, pow_zero, one_mul, add_zero, he]
    have ha : (2 : ℝ) * shortcut^[2] z = 3 * (y : ℝ) + 2 := by exact_mod_cast htwo
    have hg := lower_affine rise (show 0 < 2 by decide) (high 2)
    have hc : oddCount z 2 = 1 := by
      rw [oddCount_succ z 1, Function.iterate_one, hh, oddCount_one, ho]
    rw [hc, Nat.cast_one, pow_one] at hg
    rw [h, Nat.cast_zero]
    linarith only [ha, hg]
  · have hg := lower_affine rise (show 0 < 1 by decide) (high 1)
    rw [oddCount_one, ho, Function.iterate_one, he] at hg
    push_cast at hg
    rw [show y % 2 = 1 by omega, Nat.cast_one]
    linarith only [hg]

/-- Absolute cap from the ordinary intermediate value, and a bound
on how far below twice the grid point the start can lie. -/
theorem edge_cap {z y : ℕ} (hz : z = 2 * y + 1) (rise : Rising z)
    (high : ∀ j, 2 ^ 48 ≤ shortcut^[j] z) (cap : 3 * z + 1 ≤ 2 ^ 100) :
    edge z ≤ (2 ^ 100 - 2) / (6 * (1 - G)) ∧ edge z < 2 ^ 98 ∧
      2 * edge z ≤ (z : ℝ) + 12 := by
  have hgap := edge_gap hz rise high
  have hy : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
  have hc : 3 * (z : ℝ) + 1 ≤ 2 ^ 100 := by exact_mod_cast cap
  have he : (z : ℝ) = 2 * y + 1 := by exact_mod_cast hz
  norm_num [G] at hgap ⊢
  constructor
  · linarith only [hgap, hy, he, hc]
  constructor
  · linarith only [hgap, hy, he, hc]
  · linarith only [hgap, hy, he, hc]

#print axioms edge_gap
#print axioms edge_cap
end Winding.Lower
