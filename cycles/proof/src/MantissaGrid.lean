import MantissaWalk

/-!
# The upper crossing check synchronizes odd departures

A path is an infinite sequence of consecutive odd inputs. The first
one must already be a unit modulo 3. Every segment may start afresh.
-/

noncomputable section
namespace Winding.Mantissa
open Real

def coordinate (x : ℕ) : ℝ := Q * log x / log 2

structure Path (x a : ℕ → ℕ) : Prop where
  odd : ∀ i, x i % 2 = 1
  unit : ∀ i, x i % 3 ≠ 0
  step : ∀ i, 2 ^ a i * x (i+1) = 3*x i + 1
  high : ∀ i t : ℕ, 2^48 ≤ shortcut^[t] (x i)

def halved (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => halved a i + (a i : ℤ)

def raw (x a : ℕ → ℕ) (i : ℕ) : ℝ :=
  coordinate (x i) + (Q : ℝ) * halved a i - (P : ℝ) * i

def index (x a : ℕ → ℕ) (i : ℕ) : ℤ := ⌊raw x a i⌋

def drift : ℝ := (P : ℝ) - (Q : ℝ) * log 3 / log 2

variable {x a : ℕ → ℕ}

theorem ln2 : 0 < log 2 := log_pos (by norm_num)

theorem Path.floor48 (h : Path x a) (i : ℕ) : 2^48 ≤ x i := h.high i 0

theorem Path.pos (h : Path x a) (i : ℕ) : 0 < (x i : ℝ) :=
  by exact_mod_cast (show 0 < x i from lt_of_lt_of_le (by decide) (h.floor48 i))

private theorem before_grid (y : ℕ) (hy : 0 < (y : ℝ)) (j : ℤ) :
    (y : ℝ) < grid Q j ↔ coordinate y < (j : ℝ) := by
  have hq : 0 < (Q : ℝ) := by norm_num [Q]
  unfold coordinate grid
  rw [← log_lt_log_iff hy (rpow_pos_of_pos (by norm_num) _), log_rpow (by norm_num),
    div_mul_eq_mul_div, lt_div_iff₀ hq, div_lt_iff₀ ln2, mul_comm (log _)]

private theorem at_step (h : Path x a) (i : ℕ) :
    coordinate (3*x i + 1) = coordinate (x (i+1)) + Q * (a i : ℝ) := by
  unfold coordinate
  rw [← h.step i, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (by positivity) (h.pos _).ne', log_pow]
  have := ln2
  field_simp
  ring

theorem nonincrease (h : Path x a) (hg : GridDescent 48 88 Q) (i : ℕ) :
    index x a (i+1) ≤ index x a i := by
  let j := index x a i + 1 + P * i - Q * halved a i
  have hj : (x i : ℝ) < grid Q j := by
    rw [before_grid _ (h.pos _)]
    have hh : raw x a i < (index x a i : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [raw] at hh
    dsimp only [j]
    push_cast at hh ⊢
    linarith only [hh]
  have hh := avoids_grid (h.odd i) (h.unit i) (by decide : 0 < Q)
    estimates88.2.1 hg (h.high i) j hj
  have hx : ((3*x i + 1 : ℕ) : ℝ) < grid Q (j + P) := by exact_mod_cast hh
  rw [before_grid _ (by positivity), at_step h i] at hx
  have hu : (index x a (i+1) : ℝ) ≤ raw x a (i+1) := Int.floor_le _
  have : (index x a (i+1) : ℝ) < (index x a i : ℝ) + 1 := by
    dsimp only [j] at hx
    rw [raw, halved] at hu
    push_cast at hu hx
    linarith only [hu, hx]
  have : index x a (i+1) < index x a i + 1 := by exact_mod_cast this
  omega

theorem keep (h : Path x a) (i d : ℕ) :
    raw x a i ≤ raw x a (i+d) + d * drift := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh : coordinate (x (i+d)) + (Q : ℝ) * log 3 / log 2 ≤
        coordinate (x (i+d+1)) + (Q : ℝ) * a (i+d) := by
      rw [← at_step h (i+d)]
      unfold coordinate
      rw [← add_div, ← mul_add, add_comm (log _), ← log_mul (by norm_num) (h.pos _).ne']
      apply div_le_div_of_nonneg_right _ ln2.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num [Q])
      apply log_le_log (mul_pos (by norm_num) (h.pos _))
      push_cast
      linarith
    rw [← Nat.add_assoc]
    unfold raw at ih ⊢
    rw [halved]
    unfold drift at ih ⊢
    push_cast at ih hh ⊢
    linarith only [ih, hh]

theorem loss (h : Path x a) (d : ℕ) (c : ℤ) (hd : d * drift ≤ (c : ℝ)) :
    index x a 0 ≤ index x a d + c := by
  have h₁ : (index x a 0 : ℝ) ≤ raw x a 0 := Int.floor_le _
  have h₂ : raw x a d < (index x a d : ℝ) + 1 := Int.lt_floor_add_one _
  have : (index x a 0 : ℝ) < (index x a d : ℝ) + (c : ℝ) + 1 := by
    linarith only [h₁, h₂, keep h 0 d, hd, show raw x a (0+d) = raw x a d by simp]
  have : index x a 0 < index x a d + c + 1 := by exact_mod_cast this
  omega

theorem prices :
    span * drift ≤ 1 ∧ longSpan * drift ≤ 50 ∧ skip * drift < 101/1000 := by
  obtain ⟨_, hu, hl, _⟩ := log_intervals
  unfold drift Q P span longSpan skip
  norm_num
  have := ln2
  constructor
  · field_simp
    linarith only [hu, hl]
  constructor <;> field_simp <;> linarith only [hu, hl]

/-- The phase on the odd clock is a floor modulo Q. -/
theorem location (x a : ℕ → ℕ) (i : ℕ) :
    index x a i + P * i = ⌊coordinate (x i)⌋ + Q * halved a i := by
  have he : raw x a i = coordinate (x i) +
      ((Q * halved a i - P * i : ℤ) : ℝ) := by
    unfold raw
    push_cast
    ring
  rw [index, he, Int.floor_add_intCast]
  ring

theorem schedule (h : Path x a) (hg : GridDescent 48 88 Q) (j : ℤ) :
    ∃ i : ℕ, i + longRun < longSpan ∧ ∀ s ≤ longRun,
      ∃ m : ℤ, ⌊coordinate (x (i+s))⌋ = j + P * s + Q * m := by
  have hc := loss h longSpan 50 (by push_cast; exact prices.2.1)
  obtain ⟨i, m, hi, he, hf⟩ := whole_row _ (nonincrease h hg) hc j
  refine ⟨i, hi, ?_⟩
  intro s hs
  refine ⟨m - halved a (i+s), ?_⟩
  have hx := location x a (i+s)
  rw [hf s hs, Nat.cast_add, mul_add] at hx
  rw [mul_sub]
  omega

#print axioms nonincrease
#print axioms keep
#print axioms prices
#print axioms schedule
end Winding.Mantissa
