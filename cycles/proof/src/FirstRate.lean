import LogIntervals

/-!
# The first two admissible pairs of shortcut and odd counts

Only the crossed multiplier and an integer inequality are assumed.
The two neighboring slopes give integral coordinates of determinant one.
-/

namespace Winding.FirstRate
open Real

variable {t k : ℕ}

/-- A lower rational approximation to the slope of the two logarithms. -/
theorem lower_log :
    (766512153894657 : ℝ) * log 2 < 483615324366283 * log 3 := by
  obtain ⟨_, hu₂, hl₃, _⟩ := log_intervals
  linarith only [hu₂, hl₃]

/-- The lower determinant is strictly positive, including the case of no odd inputs. -/
theorem positive_coordinate (cross : (3 : ℕ)^k < 2^t) (ht : 0 < t) :
    (0 : ℤ) < 483615324366283 * t - 766512153894657 * k := by
  by_cases hk : k = 0
  · subst k
    omega
  have hc : (3 : ℝ)^k < 2^t := by exact_mod_cast cross
  have hl := log_lt_log (by positivity) hc
  rw [log_pow, log_pow] at hl
  have ha := mul_lt_mul_of_pos_right lower_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk) :
    (0 : ℝ) < k)
  have hb := mul_lt_mul_of_pos_left hl (by norm_num : (0 : ℝ) < 483615324366283)
  have h : ((766512153894657 : ℝ) * k) * log 2 <
      (483615324366283 * t) * log 2 := by
    linarith only [ha, hb]
  have h' := lt_of_mul_lt_mul_right h (log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact sub_pos.mpr (by exact_mod_cast h')

/-- Inverse of the integer change of coordinates. -/
theorem coordinates (t k : ℕ) :
    let D : ℤ := 431166034846567 * t - 683381996816440 * k
    let E : ℤ := 483615324366283 * t - 766512153894657 * k
    (k : ℤ) = 431166034846567 * E - 483615324366283 * D ∧
    (t : ℤ) = 683381996816440 * E - 766512153894657 * D := by
  dsimp only
  constructor <;> ring

private theorem separate {D E : ℤ} (hd : D < 2) (he : 0 < E)
    (hk : (k : ℤ) = 431166034846567 * E - 483615324366283 * D)
    (ht : (t : ℤ) = 683381996816440 * E - 766512153894657 * D) :
    (k = 378716745326851 ∧ t = 600251839738223) ∨
    (k = 431166034846567 ∧ t = 683381996816440) ∨
    (809882780173418 ≤ k ∧ 1283633836554663 ≤ t) := by
  by_cases h : D = 1
  · subst D
    have h₂ : 2 ≤ E := by omega
    by_cases h' : E = 2
    · left
      omega
    · right
      right
      omega
  · have h₀ : D ≤ 0 := by omega
    have h₁ : 1 ≤ E := by omega
    by_cases h' : D = 0 ∧ E = 1
    · right
      left
      omega
    · right
      right
      omega

/-- Below the third pair, only two exact pairs can occur. -/
theorem alternatives (cross : (3 : ℕ)^k < 2^t)
    (bound : (431166034846567 : ℤ) * t - 683381996816440 * k < 2)
    (ht : 0 < t) :
    (k = 378716745326851 ∧ t = 600251839738223) ∨
    (k = 431166034846567 ∧ t = 683381996816440) ∨
    (809882780173418 ≤ k ∧ 1283633836554663 ≤ t) := by
  obtain ⟨hk, ht'⟩ := coordinates t k
  exact separate bound (positive_coordinate cross ht) hk ht'

/-- The lower bounds and the gap after the first possible pair. -/
theorem bounds (cross : (3 : ℕ)^k < 2^t)
    (bound : (431166034846567 : ℤ) * t - 683381996816440 * k < 2)
    (ht : 0 < t) :
    378716745326851 ≤ k ∧ 600251839738223 ≤ t ∧
      ((k = 378716745326851 ∧ t = 600251839738223) ∨
       (431166034846567 ≤ k ∧ 683381996816440 ≤ t)) := by
  have h := alternatives cross bound ht
  omega

#print axioms lower_log
#print axioms positive_coordinate
#print axioms coordinates
#print axioms alternatives
#print axioms bounds
end Winding.FirstRate
