import ResetCost

/-!
# The boundary at the end of the last short interval

Only the last 4096 shortcuts and the incoming comparison with
at most 16 letters can be absent from the translated odd count.
-/
namespace Winding.History.OpenPath.ResetPrice
open Shift First FirstTilt Real SlopeOrigin Slope
noncomputable section

variable {x w i n y d k v N : ℕ}

variable {L a : ℤ}

theorem from_start (hx : 2^64 ≤ x) (hf : Failure x (1+n))
    (hv : (v:ℤ) = P * oddCount x (1+n) - (Q:ℤ)*((1+n:ℕ):ℤ)) :
    Run x (shortcut x) n (oddCount x (1+n)) v := by
  have ho := start_odd hf.1 hf.2.1 hf.2.2.2
  refine ⟨hx,rfl,start_unit hf.1 hf.2.1 hf.2.2.2,?_,?_,hv⟩
  · intro j hj
    rw [← Function.iterate_succ_apply]
    exact hf.2.2.2 _ (by omega)
  rw [oddCount_add,Function.iterate_one,oddCount_succ,oddCount_zero,
    Function.iterate_zero_apply,ho]
  omega

theorem net_odd (h : Run x w n k v) (hi : i ≤ n) (he : n < i+4096)
    (hc : Short.Below w (M*L+budget-a) i y d) :
    hgt denom y + 1 + M*P*oddCount y d - denom*d +
      denom*i - M*P*oddCount w i ≤ M*L + budget - a - k + 4112 := by
  have h₀ := h.total
  have h₁ := oddCount_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at h₁
  have h₂ := odd_bound (shortcut^[i] w) (n-i)
  have h₃ := hc.2
  have hd : oddCount y d ≤ 16 := (odd_bound y d).trans hc.1.2.1
  norm_num [score,Slope.slope,M,denom,P,Q,budget] at h₃ ⊢
  omega

theorem piece_cost (h : Run x w n k v) (hi : i ≤ n) (he : n < i+4096)
    (hc : Short.Below w (M*L+budget-a) i y d) :
    (M:ℝ)*(C w i+log w) <
      ell*((M:ℝ)*L+budget-a-k+4112) + (M:ℝ)*(1650/(x:ℝ)) := by
  have hx := h.big
  have h₀ : x ≤ w := h.stays 0 (Nat.zero_le _)
  have hi' := h.stays i hi
  have ht := log_pad hc.1 (by omega)
  have hs := fine_round y
  have hh : (hgt denom y:ℝ) + 1 + (M:ℝ)*P*oddCount y d - (denom:ℝ)*d +
      (denom:ℝ)*i - (M:ℝ)*P*oddCount w i ≤ (M:ℝ)*L + budget - a - k + 4112 := by
    exact_mod_cast net_odd h hi he hc
  have hr := mul_le_mul_of_nonneg_left hh ell_pos.le
  have hu : 1650/(shortcut^[i] w:ℝ) ≤ 1650/(x:ℝ) := div_le_div_of_nonneg_left
    (by norm_num) (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hi')
  rw [cost_log (by omega : 0<w)]
  rw [← ell_mul] at ht
  norm_num [denom,M,budget,P,Q] at ht hs hr hu ⊢
  linarith only [ht,hs,hr,hu]

theorem last_debit (h : Run x w n k v) (hi : i ≤ n) (he : n < i+4096) :
    1650/(x:ℝ)+C (shortcut^[i] w) (n-i)+1/(3*(x:ℝ)) ≤ chargeBound x := by
  have hx := h.big
  have hp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  have hu := end_charge (w:=shortcut^[i] w) (i:=n-i) (by omega : 0<x) (fun j h' => by
    rw [← Function.iterate_add_apply]
    exact h.stays _ (by omega))
  refine le_trans (add_le_add_left (add_le_add_right hu _) _) ?_
  rw [show (1650:ℝ)/x = 4950/(3*x) by field_simp; ring,←add_div,←add_div]
  unfold chargeBound
  have hle : ((n-i:ℕ):ℝ) ≤ 4096 := by exact_mod_cast (show n-i ≤ 4096 by omega)
  exact div_le_div_of_nonneg_right (by linarith only [hle]) (by positivity)

theorem fine (h : Run x w n k v) (L a : ℤ) (i : ℕ) (hi : i ≤ n)
    (he : n < i+4096) (hc : Short.Contact w (M*L+budget-a) i) :
    Z x w n < (M:ℝ)*((L:ℝ) - B w + v) + budget - a - k + margin x := by
  obtain ⟨y,d,hc⟩ := hc
  have hp := price h
  have hl := piece_cost h hi he hc
  have hu := mul_le_mul_of_nonneg_left (last_debit h hi he) (by norm_num : 0 ≤ (M:ℝ))
  have ht := cost_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at ht
  rw [ht] at hp
  apply lt_of_mul_lt_mul_left _ ell_pos.le
  have hm : ell*margin x = (M:ℝ)*chargeBound x + 4112*ell := by
    unfold margin
    have := ell_pos
    field_simp
  rw [mul_add,hm]
  norm_num [M,budget] at hp hl hu ⊢
  linarith only [hp,hl,hu]

#print axioms from_start
#print axioms net_odd
#print axioms piece_cost
#print axioms last_debit
#print axioms fine
end
end Winding.History.OpenPath.ResetPrice
