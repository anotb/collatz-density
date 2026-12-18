module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Logarithm intervals for the two period bounds

The identities log(8/9) = 3 log 2 − 2 log 3 and log(243/256) = 5 log 3 − 8 log 2
give a system of determinant −1. Both Taylor series converge rapidly.
-/

namespace Winding
open Real Finset

set_option maxHeartbeats 1500000 in
theorem log_intervals :
    0.6931471805599453094172321214581765680755 < log 2 ∧
    log 2 < 0.6931471805599453094172321214581765680756 ∧
    1.0986122886681096913952452369225257046474 < log 3 ∧
    log 3 < 1.0986122886681096913952452369225257046475 := by
  have h₁ := abs_log_sub_add_sum_range_le (x := 1 / 9) (by norm_num) 48
  have h₂ := abs_log_sub_add_sum_range_le (x := 13 / 256) (by norm_num) 36
  rw [show 1 - (1 : ℝ) / 9 = 2 ^ 3 / 3 ^ 2 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow, log_pow, abs_le] at h₁
  rw [show 1 - (13 : ℝ) / 256 = 3 ^ 5 / 2 ^ 8 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow, log_pow, abs_le] at h₂
  norm_num [sum_range_succ] at h₁ h₂
  obtain ⟨h₁a, h₁b⟩ := h₁
  obtain ⟨h₂a, h₂b⟩ := h₂
  constructor
  · linarith only [h₁b, h₂b]
  constructor
  · linarith only [h₁a, h₂a]
  constructor
  · linarith only [h₁b, h₂b]
  · linarith only [h₁a, h₂a]

end Winding
