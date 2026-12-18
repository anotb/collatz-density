import BoundedClock

/-! Direct comparison against the tilted floor at a contact with a prescribed phase. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

variable {x i y d w N : ℕ} {K : ℤ} {F T : Table}

private theorem word_loss (y : ℕ) (hd : d ≤ 16) :
    2*offset y d + 3*coeff y d ≤ 3284*2^d := by
  have hh : ∀ n : Fin 17, 5*3^n.val ≤ (3286:ℕ)*2^n.val := by decide +kernel
  have hp : 5*3^d ≤ 3286*2^d := hh ⟨d,by omega⟩
  obtain ⟨ha,hb⟩ := word_bounds y d
  omega

private theorem log_loss (hp : Path 16 w y d) (hf : 2^48 ≤ w) :
    log ((w:ℝ)-1642) + d * log 2 ≤
      oddCount y d * log 3 + log ((y:ℝ)-3/2) := by
  have hw : 0 < (w:ℝ)-1642 := by linarith only [floor_real hf]
  have ht : (2:ℝ)^d * w = (3:ℝ)^oddCount y d * y + offset y d := by
    rw [← hp.2.2]
    exact_mod_cast affine y d
  have hc : (2:ℝ)*offset y d + 3*3^oddCount y d ≤ 3284*2^d := by
    have h := word_loss y hp.2.1
    unfold coeff at h
    exact_mod_cast h
  have h : (2:ℝ)^d * ((w:ℝ)-1642) ≤ 3^oddCount y d * ((y:ℝ)-3/2) := by
    linarith only [ht,hc]
  have hy : 0 < (y:ℝ)-3/2 :=
    pos_of_mul_pos_right ((by positivity : 0 < (2:ℝ)^d * ((w:ℝ)-1642)).trans_le h)
      (by positivity)
  have a := log_le_log (by positivity) h
  rw [log_mul (by positivity) hw.ne',log_mul (by positivity) hy.ne',log_pow,log_pow] at a
  linarith only [a]

private theorem log_difference (hf : 2^48 ≤ w) :
    log w - log ((w:ℝ)-1642) < 1650/(w:ℝ) := by
  have hF := floor_real hf
  have hw' : (0:ℝ) < w := by linarith only [hF]
  have hs' : 0 < (w:ℝ)-1642 := by linarith only [hF]
  calc
    _ = log ((w:ℝ)/((w:ℝ)-1642)) := (log_div hw'.ne' hs'.ne').symm
    _ ≤ (w:ℝ)/((w:ℝ)-1642)-1 := log_le_sub_one_of_pos (by positivity)
    _ = 1642/((w:ℝ)-1642) := by field_simp; ring
    _ < 1650/(w:ℝ) := by
      rw [div_lt_div_iff₀ hs' hw']
      linarith only [hF]

def base : ℝ := 12089 / 100000

private theorem log_contact (hf : High x) (hc : Below x K i y d)
    (hi : q0 ≤ oddCount x i + 100000000001) :
    log ((shortcut^[i] x:ℝ) - 1642) ≤
      ell * ((K:ℝ) + base + P * (oddCount x i:ℝ) - Q * (i:ℝ)) := by
  have hv : (budget:ℝ) - oddCount x i + oddCount y d ≤ M * base := by
    have hi' : (q0:ℝ) ≤ oddCount x i + (100000000001:ℝ) := by exact_mod_cast hi
    have hd' : (oddCount y d:ℝ) ≤ 16 := by exact_mod_cast (odd_le y d).trans hc.1.2.1
    norm_num [q0,M,budget,base] at hi' ⊢
    linarith only [hi',hd']
  have ha : (M:ℝ)*log ((y:ℝ)-3/2) < (Slope.point x K i y d:ℝ) * ell := by
    rw [← div_lt_iff₀ ell_pos]
    have he : (M:ℝ)*log ((y:ℝ)-3/2) / ell = (denom:ℝ)*log ((y:ℝ)-3/2) / log 2 := by
      rw [ell,div_div_eq_mul_div,denom,Int.cast_mul,Int.cast_natCast]
      ring
    rw [he]
    exact Int.floor_lt.mp (point_above hc)
  have hl := log_loss hc.1 (hf i)
  rw [← ell_mul] at hl
  have hp := mul_le_mul_of_nonneg_left
    (show log 3 ≤ (P:ℝ) * ell from sub_nonneg.mp eta_pos.le)
    (Nat.cast_nonneg (α := ℝ) (oddCount y d))
  have hw := mul_le_mul_of_nonneg_left hv ell_pos.le
  norm_num [Slope.point,cut,slope,denom,M] at ha hw
  norm_num [P,Q] at hp hl ⊢
  linarith only [ha,hw,hl,hp]

theorem contact_charge (hf : High x) (hc : Contact x K i)
    (hi : q0 ≤ oddCount x i + 100000000001) :
    ell * (b x i - K - base) < 4951 * (1/(3*(shortcut^[i] x:ℝ)+1)) := by
  obtain ⟨y,d,hd⟩ := hc
  have hl := log_contact hf hd hi
  refine lt_of_le_of_lt ?_ ((log_difference (hf i)).trans (charge_dominates (hf i)))
  rw [b,mul_sub,mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ ell_pos.ne']
  linarith only [hl]

theorem later_charge (h : Data F T N) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hc : Contact x K 0) (hi : oddCount x i + 17 < N) :
    ∃ j, oddCount x j ≤ oddCount x i + 120 ∧ i ≤ j ∧ Contact x K j ∧
      1/(3*(shortcut^[i] x:ℝ)+1) - 120*eta ≤ ell * (b x j - b x i) := by
  let w := shortcut^[i] x
  obtain ⟨a,ho,hw,he⟩ := first_odd (lt_of_lt_of_le (by decide) (hf i) : 0 < w)
  have hbound : oddCount x (i+(a+1)) + 16 < N := by
    rw [oddCount_add,oddCount_succ]
    unfold w at he ho
    omega
  obtain ⟨t,h₁,h₂,hj⟩ := nearby h hf hal hc (i+(a+1)) hbound
  let j := t-i
  have hti : t = i+j := by unfold j; omega
  have haj : a < j := by omega
  have ht : oddCount w j ≤ 120 := by
    have h' := oddCount_add w a (j-a)
    rw [Nat.add_sub_of_le (by omega),he,zero_add] at h'
    rw [h']
    exact (odd_bound _ _).trans (by omega)
  have hw' : (shortcut^[a] w:ℝ) ≤ w := by exact_mod_cast hw
  have hp : 1/(3*(w:ℝ)+1) ≤ g (shortcut^[a] w) :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ)<3*shortcut^[a] w+1)
      (by linarith only [hw'])).trans (odd_charge ho)
  have hsum : g (shortcut^[a] w) ≤ ∑ s ∈ range j, g (shortcut^[s] w) :=
    single_le_sum (f := fun s => g (shortcut^[s] w)) (fun _ _ => g_nonneg _)
      (mem_range.mpr haj)
  refine ⟨t,?_,by omega,hj,?_⟩
  · rw [hti,oddCount_add]
    exact Nat.add_le_add_left ht _
  rw [hti,b_diff hf]
  refine sub_le_sub (hp.trans hsum) ?_
  rw [mul_comm eta]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) eta_pos.le

#print axioms contact_charge
#print axioms later_charge
end
end Winding.Slope.Bounded
