import ShiftRotation

/-!
# Shifted heights and exact grid inequalities

All prefix lengths refer to the shortcut clock, including even steps.
-/

namespace Winding.Shift
open Real

noncomputable def height_shift (c : ℝ) (q : ℤ) (z : ℕ) : ℤ :=
  ⌊(q : ℝ) * log ((z : ℝ) - c) / log 2⌋

variable {c : ℝ} {p q : ℤ}

private theorem log2pos : 0 < log 2 := log_pos (by norm_num)

theorem shifted_pos {z : ℕ} (hc : c ≤ 3 / 2) (hz : 2 ^ 48 ≤ z) :
    0 < (z : ℝ) - c := by
  have hx : (2 : ℝ) ^ 48 ≤ z := by exact_mod_cast hz
  linarith only [hx, hc]

theorem height_half (hc : 0 ≤ c) (hc' : c ≤ 3 / 2) (hq : 0 < q)
    (t : ℕ) (ht : 2 ^ 48 ≤ t) :
    height_shift c q t + q ≤ height_shift c q (2 * t) := by
  have hx := shifted_pos hc' ht
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have h : 2 * ((t : ℝ) - c) ≤ ((2 * t : ℕ) : ℝ) - c := by
    push_cast
    linarith only [hc]
  have hg := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hx.ne'] at hg
  unfold height_shift
  apply Int.le_floor.mpr
  rw [Int.cast_add, le_div_iff₀ log2pos]
  have he := (le_div_iff₀ log2pos).mp (Int.floor_le ((q : ℝ) * log ((t : ℝ) - c) / log 2))
  linarith only [he, mul_le_mul_of_nonneg_left hg hqr.le]

theorem grid_pos (q j : ℤ) : 0 < grid q j := rpow_pos_of_pos (by norm_num) _

theorem grid_mul (q i j : ℤ) : grid q (i + j) = grid q i * grid q j := by
  unfold grid
  rw [Int.cast_add, add_div, rpow_add (by norm_num)]

theorem grid_q (hq : 0 < q) : grid q q = 2 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold grid
  rw [div_self hqr.ne', rpow_one]

theorem grid_pow (q i : ℤ) (n : ℕ) : grid q (i * n) = grid q i ^ n := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, grid_mul, ih, pow_succ]

theorem grid_mono (hq : 0 < q) {i j : ℤ} (h : i ≤ j) : grid q i ≤ grid q j :=
  rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem height_spec (hc : c ≤ 3 / 2) (hq : 0 < q) {z : ℕ} (hz : 2 ^ 48 ≤ z) :
    grid q (height_shift c q z) ≤ (z : ℝ) - c ∧
      (z : ℝ) - c < grid q (height_shift c q z + 1) := by
  have hx := shifted_pos hc hz
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hi (j : ℤ) : (z : ℝ) - c < grid q j ↔ (q : ℝ) * log ((z : ℝ) - c) / log 2 < j := by
    rw [← log_lt_log_iff hx (grid_pos q j)]
    unfold grid
    rw [log_rpow (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ hqr,
      div_lt_iff₀ log2pos, mul_comm (log _)]
  constructor
  · rw [← not_lt, hi, not_lt]
    exact Int.floor_le _
  · rw [hi, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _

/-- A single grid point serves all nonempty prefixes at the chosen departure. -/
theorem real_prefix {k : ℕ} {x a : ℕ → ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (hc : 0 ≤ c) (hc' : c ≤ 3 / 2) (hq : 0 < q)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ i < k, (∀ j : ℕ, 2 ^ 48 ≤ shortcut^[j] (x i)) ∧
      ∃ m : ℤ, (x i : ℝ) - c < grid q m ∧
        ∀ j : ℕ, 0 < j → grid q p ^ oddCount (x i) j * grid q m ≤
          2 ^ j * ((shortcut^[j] (x i) : ℝ) - c) := by
  obtain ⟨i, hi, hstay, hp⟩ :=
    prefix_witness C ho hf (height_shift c q) (height_half hc hc' hq) h
  refine ⟨i, hi, hstay, height_shift c q (x i) + 1, (height_spec hc' hq (hf i hi)).2, ?_⟩
  intro j hj
  have hh := grid_mono hq (hp j hj)
  rw [grid_mul, grid_pow, grid_mul q (height_shift c q (shortcut^[j] (x i))),
    grid_pow, grid_q hq, mul_comm, mul_comm (grid q (height_shift c q (shortcut^[j] (x i))))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (height_spec hc' hq (hstay j)).1 (by positivity))

/-- Elementary exponential lower bound with the unnormalized logarithmic excess. -/
theorem grid_growth (p : ℤ) (hq : 0 < q) :
    3 * (1 + excess p q / q) ≤ grid q p := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : log (grid q p / 3) = excess p q / q := by
    rw [log_div (grid_pos q p).ne' (by norm_num)]
    unfold grid excess
    rw [log_rpow (by norm_num)]
    field_simp
  have h := log_le_sub_one_of_pos (div_pos (grid_pos q p) (by norm_num : (0 : ℝ) < 3))
  rw [he] at h
  linarith only [h]

#print axioms height_half
#print axioms real_prefix
#print axioms grid_growth
end Winding.Shift
