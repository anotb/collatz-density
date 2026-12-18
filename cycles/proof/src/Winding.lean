import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic crossings in positive Collatz cycles

A date is one departure under the accelerated odd map. The proofs allow
arbitrary positive inputs and do not require the period to be least.
-/

open Finset Real

noncomputable section
namespace Winding

/-- The clock counts halvings over the period. -/
def clock (k : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range k, a i

/-- A positive closed path. Oddness is needed only by the finite sieve. -/
structure Cycle (k : ℕ) (x a : ℕ → ℕ) : Prop where
  length_pos : 0 < k
  closed : x k = x 0
  positive : ∀ i < k, 0 < x i
  step : ∀ i < k, 2 ^ a i * x (i + 1) = 3 * x i + 1

/-- Grid boundary of index j at resolution q. -/
def grid (q j : ℤ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / q)

private def lift (q : ℤ) (z : ℝ) : ℝ := (q : ℝ) * log z / log 2

private theorem log2pos : 0 < log 2 := log_pos (by norm_num)

private theorem lt_grid_iff {z : ℝ} {q j : ℤ} (hq : 0 < q) (hz : 0 < z) :
    z < grid q j ↔ lift q z < j := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold grid lift
  rw [← log_lt_log_iff hz (rpow_pos_of_pos (by norm_num) _),
    log_rpow (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ hqr,
    div_lt_iff₀ log2pos, mul_comm (log z)]

variable {k : ℕ} {x a : ℕ → ℕ} {p q : ℤ}

private theorem lift_step {d z w : ℕ} (he : 2 ^ d * w = 3 * z + 1) (q : ℤ) :
    lift q (3 * (z : ℝ) + 1) = lift q w + (d : ℝ) * q := by
  have hs : (2 : ℝ) ^ d * w = 3 * (z : ℝ) + 1 := by
    exact_mod_cast he
  have hn : (w : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (ne_of_gt (by positivity : 0 < 3 * (z : ℝ) + 1)) hs.symm
  unfold lift
  rw [← hs, log_mul (by positivity) hn, log_pow]
  have hl := log2pos
  field_simp
  ring

/-- Any integral height function that closes must have a surplus date. -/
private theorem surplus (y : ℕ → ℤ) (hclose : y k = y 0)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ i < k, y i + 1 + p ≤ y (i + 1) + (a i : ℤ) * q := by
  by_contra! hbad
  have hs : ∑ i ∈ range k, ((y (i + 1) - y i) + (a i : ℤ) * q) ≤
      ∑ _i ∈ range k, p := by
    apply sum_le_sum
    intro i hi
    have := hbad i (mem_range.mp hi)
    omega
  rw [sum_add_distrib, sum_range_sub, hclose, sub_self, zero_add, ← sum_mul,
    sum_const, card_range, nsmul_eq_mul] at hs
  exact h.not_ge (by simpa only [clock, Nat.cast_sum] using hs)

/-- A strict excess of the clock ratio forces a crossing on the prescribed grid. -/
theorem crossing (C : Cycle k x a) (hq : 0 < q)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ i < k, ∃ j : ℤ, (x i : ℝ) < grid q j ∧
      grid q (j + p) ≤ 3 * (x i : ℝ) + 1 := by
  let y : ℕ → ℤ := fun i => ⌊lift q (x i)⌋
  obtain ⟨i, hi, hs⟩ := surplus y (by simp only [y, C.closed]) h
  have hx : 0 < (x i : ℝ) := by exact_mod_cast C.positive i hi
  refine ⟨i, hi, y i + 1, (lt_grid_iff hq hx).mpr ?_, ?_⟩
  · rw [Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  · rw [← not_lt, lt_grid_iff hq (by positivity), not_lt, lift_step (C.step i hi)]
    calc
      _ ≤ ((y (i + 1) + (a i : ℤ) * q : ℤ) : ℝ) := by exact_mod_cast hs
      _ ≤ _ := by
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        exact add_le_add (Int.floor_le _) le_rfl

/-- Below (or at) log₂ 3 the clock hypothesis holds on every positive cycle. -/
theorem lower_rate (C : Cycle k x a) (hq : 0 < q)
    (h : (p : ℝ) * log 2 ≤ q * log 3) :
    (k : ℤ) * p < (clock k a : ℤ) * q := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : ∑ _i ∈ range k, (p : ℝ) <
      ∑ i ∈ range k, ((lift q (x (i + 1)) - lift q (x i)) + (a i : ℝ) * q) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr C.length_pos.ne')
    intro i hi
    have hi' := mem_range.mp hi
    have hx : 0 < (x i : ℝ) := by exact_mod_cast C.positive i hi'
    have hg := mul_lt_mul_of_pos_left
      (log_lt_log (by positivity : 0 < 3 * (x i : ℝ)) (lt_add_one _)) hqr
    rw [log_mul (by norm_num) hx.ne'] at hg
    have hl : (p : ℝ) < lift q (3 * (x i : ℝ) + 1) - lift q (x i) := by
      unfold lift
      rw [← sub_div, lt_div_iff₀ log2pos]
      linarith only [h, hg]
    rw [lift_step (C.step i hi')] at hl
    linarith only [hl]
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib,
    sum_range_sub (fun i => lift q (x i)), C.closed, sub_self, zero_add,
    ← sum_mul, ← Nat.cast_sum] at hs
  unfold clock
  exact_mod_cast hs

/-- The lower-ratio crossing does not need an independent bound on the period. -/
theorem lower_crossing (C : Cycle k x a) (hq : 0 < q)
    (h : (p : ℝ) * log 2 ≤ q * log 3) :
    ∃ i < k, ∃ j : ℤ, (x i : ℝ) < grid q j ∧
      grid q (j + p) ≤ 3 * (x i : ℝ) + 1 :=
  crossing C hq (lower_rate C hq h)

/-- The logarithmic excess is not divided by the denominator. -/
def excess (p q : ℤ) : ℝ := (p : ℝ) * log 2 - q * log 3

private theorem grid_pos (q j : ℤ) : 0 < grid q j :=
  rpow_pos_of_pos (by norm_num) _

private theorem grid_add (q j p : ℤ) : grid q (j + p) = grid q j * grid q p := by
  unfold grid
  rw [Int.cast_add, add_div, rpow_add (by norm_num)]

private theorem grid_growth (p : ℤ) (hq : 0 < q) :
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

/-- A local crossing above log₂ 3 has a positive gap at most 1/3.
The strict cutoff applies to the boundary itself, hence also to its departure. -/
theorem upper_bounds {z : ℝ} {j : ℤ} (hq : 0 < q) (hd : 0 < excess p q)
    (hlo : z < grid q j) (hhi : grid q (j + p) ≤ 3 * z + 1) :
    0 < grid q j - z ∧ grid q j - z < 1 / 3 ∧
      3 * grid q j * excess p q < q := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [grid_add] at hhi
  have hg := (mul_le_mul_of_nonneg_left (grid_growth p hq) (grid_pos q j).le).trans hhi
  have hp := mul_pos (grid_pos q j) (div_pos hd hqr)
  have hb : 3 * grid q j * (excess p q / q) < 1 := by
    linarith only [hlo, hg]
  rw [← mul_div_assoc, div_lt_iff₀ hqr, one_mul] at hb
  exact ⟨sub_pos.mpr hlo, by linarith only [hp, hg], hb⟩

/-- The cutoff applies to any individual crossing, including on open paths. -/
theorem boundary_cap {B : ℕ} {j : ℤ} {z : ℝ} (hq : 0 < q)
    (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q)
    (hlo : z < grid q j) (hhi : grid q (j + p) ≤ 3 * z + 1) :
    grid q j - z < 1 / 3 ∧ grid q j < 2 ^ B := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd : 0 < excess p q := pos_of_mul_pos_right (hqr.trans hcap) (by positivity)
  obtain ⟨_, hgap, hb⟩ := upper_bounds hq hd hlo hhi
  refine ⟨hgap, ?_⟩
  by_contra! hy
  exact (hb.trans hcap).not_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num)) hd.le)

/-- Finite height reduction for a ratio above log₂ 3. -/
theorem upper_crossing (C : Cycle k x a) (hq : 0 < q)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) {B : ℕ}
    (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q) :
    ∃ i < k, ∃ j : ℤ, (x i : ℝ) < grid q j ∧
      grid q (j + p) ≤ 3 * (x i : ℝ) + 1 ∧
      grid q j - x i < 1 / 3 ∧ grid q j < 2 ^ B := by
  obtain ⟨i, hi, j, hlo, hhi⟩ := crossing C hq h
  exact ⟨i, hi, j, hlo, hhi, boundary_cap hq hcap hlo hhi⟩

/-- The second and all subsequent departures on a path are units modulo three. -/
theorem next_unit {d z w : ℕ} (he : 2 ^ d * w = 3 * z + 1) : w % 3 ≠ 0 := by
  intro h
  have hs := congrArg (fun n : ℕ => n % 3) he
  change 2 ^ d * w % 3 = (3 * z + 1) % 3 at hs
  rw [Nat.mul_mod, h, mul_zero, Nat.zero_mod] at hs
  omega

/-- A cycle cannot contain a multiple of three, including at date zero. -/
theorem unit_mod_three (C : Cycle k x a) {i : ℕ} (hi : i < k) :
    x i % 3 ≠ 0 := by
  have aux : ∀ t < k, x (t + 1) % 3 ≠ 0 := fun t ht => next_unit (C.step t ht)
  cases i with
  | zero =>
    rw [← C.closed, ← Nat.sub_add_cancel C.length_pos]
    exact aux (k - 1) (by omega)
  | succ t => exact aux t (by omega)

/-- Split the grid into the octaves and residues traversed by the finite search. -/
theorem dyadic_grid {F B : ℕ} {j : ℤ} (hq : 0 < q)
    (hlo : (2 : ℝ) ^ F < grid q j) (hhi : grid q j < 2 ^ B) :
    ∃ b : ℕ, F ≤ b ∧ b < B ∧ ∃ r : ℤ, 0 ≤ r ∧ r < q ∧
      grid q j = 2 ^ b * grid q r := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hf : (F : ℤ) ≤ j / q := by
    apply (Int.le_ediv_iff_mul_le hq).mpr
    by_contra! h
    have h' : (j : ℝ) / q ≤ F := (div_le_iff₀ hqr).mpr (by exact_mod_cast h.le)
    have he := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h'
    rw [rpow_natCast] at he
    exact hlo.not_ge he
  have hb : j / q < (B : ℤ) := by
    apply (Int.ediv_lt_iff_lt_mul hq).mpr
    by_contra! h
    have h' : (B : ℝ) ≤ (j : ℝ) / q := (le_div_iff₀ hqr).mpr (by exact_mod_cast h)
    have he := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h'
    rw [rpow_natCast] at he
    exact hhi.not_ge he
  let b := (j / q).toNat
  have he : (b : ℤ) = j / q := Int.toNat_of_nonneg (by omega)
  refine ⟨b, by omega, by omega, j % q, Int.emod_nonneg j hq.ne',
    Int.emod_lt_of_pos j hq, ?_⟩
  have hj : (b : ℤ) * q + j % q = j := by
    rw [he, mul_comm]
    exact Int.mul_ediv_add_emod j q
  calc
    grid q j = grid q ((b : ℤ) * q + j % q) := congrArg (grid q) hj.symm
    _ = 2 ^ b * grid q (j % q) := by
      rw [grid_add]
      unfold grid
      rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hqr.ne', rpow_natCast]

/-- An upward approximation with error at most 1/1024 keeps the true integer
and passes the seven-bit test. This statement does not assume machine arithmetic. -/
theorem rounded_filter {n : ℕ} {y u : ℝ} (hlo : (n : ℝ) < y)
    (hgap : y - n < 1 / 3) (hu : y ≤ u) (herr : u - y ≤ 1 / 1024) :
    ⌊128 * u⌋₊ / 128 = n ∧ ⌊128 * u⌋₊ % 128 ≤ 42 := by
  have hpos : 0 ≤ 128 * u := by linarith only [hlo, hu, Nat.cast_nonneg (α := ℝ) n]
  have h₁ : 128 * n ≤ ⌊128 * u⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hlo, hu]
  have h₂ : ⌊128 * u⌋₊ < 128 * n + 43 := by
    apply (Nat.floor_lt hpos).mpr
    push_cast
    linarith only [hgap, herr]
  omega

private theorem price_identity {z : ℝ} (hz : 0 < z) (hq : 0 < q) :
    log (1 + 1 / (3 * z)) =
      (lift q (3 * z + 1) - lift q z) * (log 2 / q) - log 3 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have h₂ := log2pos
  rw [show 1 + 1 / (3 * z) = (3 * z + 1) / (3 * z) by field_simp,
    log_div (by positivity) (by positivity), log_mul (by norm_num) hz.ne']
  unfold lift
  field_simp
  ring

/-- On any finite path avoiding crossings, the fractional height contributes
less than one grid spacing in total. There is no closure or least-period hypothesis. -/
theorem segment_price {L : ℕ} (hq : 0 < q)
    (hx : ∀ i < L, 0 < x i)
    (ha : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (havoid : ∀ i < L, ∀ j : ℤ, (x i : ℝ) < grid q j →
      3 * (x i : ℝ) + 1 < grid q (j + p)) :
    ∑ i ∈ range L, log (1 + 1 / (3 * (x i : ℝ))) <
      L * ((p : ℝ) * log 2 / q - log 3) + log 2 / q := by
  let y : ℕ → ℤ := fun i => ⌊lift q (x i)⌋
  let r : ℕ → ℝ := fun i => lift q (x i) - (y i : ℝ)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp := div_pos log2pos hqr
  have hs : ∑ i ∈ range L, log (1 + 1 / (3 * (x i : ℝ))) ≤
      ∑ i ∈ range L, (((p : ℝ) * log 2 / q - log 3) +
        (r (i + 1) - r i) * (log 2 / q)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hz : 0 < (x i : ℝ) := by exact_mod_cast hx i hi'
    have hb : (x i : ℝ) < grid q (y i + 1) := by
      rw [lt_grid_iff hq hz, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one _
    have hh := (lt_grid_iff hq (by positivity : 0 < 3 * (x i : ℝ) + 1)).mp
      (havoid i hi' _ hb)
    rw [lift_step (ha i hi')] at hh
    have hl : y (i + 1) + (a i : ℤ) * q < y i + 1 + p := by
      apply (Int.cast_lt (R := ℝ)).mp
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      exact lt_of_le_of_lt (add_le_add (Int.floor_le _) le_rfl) hh
    have hd : (y (i + 1) : ℝ) + (a i : ℝ) * q ≤ (y i : ℝ) + p := by
      exact_mod_cast (show y (i + 1) + (a i : ℤ) * q ≤ y i + p by omega)
    have hw : lift q (3 * (x i : ℝ) + 1) - lift q (x i) ≤
        (p : ℝ) + (r (i + 1) - r i) := by
      rw [lift_step (ha i hi')]
      unfold r
      linarith only [hd]
    rw [price_identity hz hq]
    calc
      _ ≤ ((p : ℝ) + (r (i + 1) - r i)) * (log 2 / q) - log 3 :=
        sub_le_sub (mul_le_mul_of_nonneg_right hw hp.le) le_rfl
      _ = _ := by ring
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul,
    sum_range_sub] at hs
  have hr₀ : 0 ≤ r 0 := sub_nonneg.mpr (Int.floor_le _)
  have hrL : r L < 1 := by
    unfold r y
    linarith only [Int.lt_floor_add_one (lift q (x L))]
  have hr : r L - r 0 < 1 := by linarith only [hr₀, hrL]
  have hh := mul_lt_mul_of_pos_right hr hp
  exact lt_of_le_of_lt hs (by linarith only [hh])

#print axioms crossing
#print axioms lower_crossing
#print axioms upper_bounds
#print axioms upper_crossing
#print axioms dyadic_grid
#print axioms unit_mod_three
#print axioms rounded_filter
#print axioms segment_price

end Winding
