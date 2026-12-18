import OpenEndpoints

/-!
# A uniform bound at every good endpoint

At the floor in this problem, 1650/w is strictly smaller than
4951/(3w+1). Since 121*4951 < 600000, even equality at 600000η
forces a gain strictly greater than η. A linear iteration thus
suffices to contradict the uniform upper bound.
-/
namespace Winding.History.OpenPath
open Shift Real
noncomputable section

variable {x i : ℕ} {F : Table}

theorem endpoint_bound (hs : SmallDescent 48) (hx : x%3 ≠ 0)
    (hn : Nonsettling x) (hi : Good x i) :
    excessAt x i < 1650/(shortcut^[i] x : ℝ) := by
  let w := shortcut^[i] x
  have hh : (B w : ℝ) ≤ (B x:ℝ) + (P:ℝ)*oddCount x i - (Q:ℝ)*i := by
    change B w ≤ B x + P * oddCount x i - Q * (i:ℤ) at hi
    exact_mod_cast hi
  apply lt_of_le_of_lt _ (potential_lower hs (unit_forward hx i)
    (high_forward (stays_high hs hx hn) i))
  calc
    _ = log w - ell*((B x:ℝ) + (P:ℝ)*oddCount x i - (Q:ℝ)*i + 1) := by
      rw [excessAt,cost_log (by omega : 0<x),potential]
      unfold w
      ring
    _ ≤ log w - ell*((B w:ℝ)+1) :=
      sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) ell_pos.le)
    _ = -potential w := by unfold potential; ring

theorem charge_dominates {w : ℕ} (hw : 2^48 ≤ w) :
    1650/(w:ℝ) < 4951 * (1/(3*(w:ℝ)+1)) := by
  have h := floor_real hw
  have hw' : (0:ℝ) < w := by linarith only [h]
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ hw' (by positivity)]
  linarith only [h]

theorem endpoint_gain (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hx : x%3 ≠ 0) (hn : Nonsettling x) (hi : Good x i)
    (h : 600000*eta ≤ excessAt x i) :
    ∃ k, i < k ∧ Good x k ∧ excessAt x i + eta < excessAt x k := by
  let w := shortcut^[i] x
  have hb : excessAt x i < 4951 * (1/(3*(w:ℝ)+1)) :=
    (endpoint_bound hs hx hn hi).trans (charge_dominates (stays_high hs hx hn i))
  have hprice : 121*eta < 1/(3*(w:ℝ)+1) := by linarith only [h,hb,eta_pos]
  obtain ⟨j,hj,hg,hcharge⟩ :=
    next_charge hs hv hm (unit_forward hx i) (nonsettling_forward hn i)
  have hgain : eta < C w j := by
    apply lt_of_lt_of_le _ hcharge
    linarith only [hprice]
  refine ⟨i+j, by omega, good_add hi hg, ?_⟩
  unfold excessAt
  rw [cost_add]
  unfold w at hgain
  linarith only [hgain]

theorem endpoint_excess (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hx : x%3 ≠ 0) (hn : Nonsettling x) (hi : Good x i) :
    excessAt x i < 600000*eta := by
  by_contra! h
  have loop : ∀ n : ℕ, ∃ j, Good x j ∧
      600000*eta + n*eta ≤ excessAt x j := by
    intro n
    induction n with
    | zero => exact ⟨i,hi,by simpa only [Nat.cast_zero,zero_mul,add_zero] using h⟩
    | succ n ih =>
      obtain ⟨j,hj,he⟩ := ih
      have hstart := (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) eta_pos.le)).trans he
      obtain ⟨k,_,hk,hgain⟩ := endpoint_gain hs hv hm hx hn hj hstart
      refine ⟨k,hk,?_⟩
      rw [Nat.cast_succ n, add_mul, one_mul, ← add_assoc]
      exact (add_le_add he le_rfl).trans hgain.le
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/eta)
  obtain ⟨j,hj,he⟩ := loop n
  have hf := floor_real (stays_high hs hx hn j)
  have hcap : 1650/(shortcut^[j] x : ℝ) < 1 := by
    rw [div_lt_iff₀ (by linarith only [hf] : (0:ℝ)<shortcut^[j] x)]
    linarith only [hf]
  have hbig := (div_lt_iff₀ eta_pos).mp hn'
  have hsmall := (endpoint_bound hs hx hn hj).trans hcap
  linarith only [hbig,hsmall,he,eta_pos]

#print axioms endpoint_bound
#print axioms charge_dominates
#print axioms endpoint_gain
#print axioms endpoint_excess
end
end Winding.History.OpenPath
