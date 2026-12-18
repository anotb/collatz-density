import OpenPrefix

/-!
# Tilting the clock by one unit

Lift the old integer grid by the factor M. Subtracting one per odd
departure from its slope makes each transported height gain precisely
the net number of odd moves. This applies to off-orbit ancestors too.
-/
namespace Winding.Slope
open History History.OpenPath Shift Real
noncomputable section

abbrev M : ℤ := 550000000000000
abbrev slope : ℤ := M * P - 1
abbrev denom : ℤ := M * Q
abbrev budget : ℤ := 550000005500000
abbrev count : ℕ := 550000006000017

theorem denom_pos : 0 < denom := by decide

theorem height_cap : Cap slope denom 101 := by
  obtain ⟨hl,_,_,hu⟩ := log_intervals
  norm_num [Cap, excess, slope, denom, M, P, Q]
  linarith only [hl,hu]

theorem odd_le (z i : ℕ) : oddCount z i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [oddCount_succ]
    omega

theorem floor_lift (z : ℕ) : M * hgt Q z ≤ hgt denom z := by
  unfold hgt height_shift denom
  apply Int.le_floor.mpr
  push_cast
  simp only [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Int.floor_le _)
    (by norm_num)

def cut (x : ℕ) (K : ℤ) (i : ℕ) : ℤ :=
  M*K + budget + slope * oddCount x i - denom*i

def Below (x : ℕ) (K : ℤ) (i y d : ℕ) : Prop :=
  Path 16 (shortcut^[i] x) y d ∧ score (hgt denom) slope denom y d < cut x K i

def Contact (x : ℕ) (K : ℤ) (i : ℕ) : Prop := ∃ y d, Below x K i y d

def FloorBound (x : ℕ) (K : ℤ) : Prop :=
  ∀ i : ℕ, K ≤ B (shortcut^[i] x) + (Q:ℤ)*i - P * oddCount x i

variable {x y z i d : ℕ} {K : ℤ}

theorem net_bound (hf : FloorBound x K) (hc : Below x K i y d) :
    (oddCount x i:ℤ) - oddCount y d < budget := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have h : K ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount x i :=
    (hf i).trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left h (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold cut slope denom at h₂
  linarith only [h₁,h₂,floor_lift y]

/-- An odd step at most doubles the current state. -/
theorem size_bound (hf : High x) (j : ℕ) :
    2^j * shortcut^[j] x ≤ 2^(2 * oddCount x j) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',oddCount_succ,pow_succ,mul_assoc,shortcut_eq]
    have hz : 1 ≤ shortcut^[j] x := le_trans (by decide : 1 ≤ 2^48) (hf j)
    rcases (show shortcut^[j] x % 2 = 0 ∨ shortcut^[j] x % 2 = 1 by omega) with h|h
    · simpa [h] using ih
    · rw [h,pow_one,mul_add 2 _ 1,pow_add]
      have h₁ := Nat.mul_le_mul_left (2^j)
        (show 3 * shortcut^[j] x + 1 ≤ 4 * shortcut^[j] x by omega)
      refine h₁.trans ?_
      rw [mul_left_comm]
      simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 4 ih

theorem time_bound (hf : High x) (j : ℕ) : j ≤ 2 * oddCount x j + x := by
  have hv : 1 ≤ shortcut^[j] x := le_trans (by decide : 1 ≤ 2^48) (hf j)
  have hr : 2^j ≤ 2^(2*oddCount x j + x) := by
    rw [pow_add]
    calc
      _ ≤ 2^j * shortcut^[j] x := Nat.le_mul_of_pos_right _ hv
      _ ≤ 2^(2*oddCount x j) * x := size_bound hf j
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
  by_contra! hn
  exact hr.not_gt (Nat.pow_lt_pow_right (by decide) hn)

#print axioms height_cap
#print axioms floor_lift
#print axioms net_bound
#print axioms time_bound
end
end Winding.Slope
