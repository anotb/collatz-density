import BoundedCharge
import Mathlib.Algebra.Order.Ring.Pow

/-! Doubling on contacts. Fifteen batches of 5000 nonempty spans suffice. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x i N : ℕ} {K : ℤ} {F T : Table}

private def growth : ℝ := 1 + 1/5000

private theorem doubled : (2:ℝ)^15 ≤ growth^75000 := by
  have h : 2 ≤ growth^5000 := by
    calc
      (2:ℝ) = 1 + ((5000:ℕ):ℝ) * (1/5000) := by norm_num
      _ ≤ growth^5000 := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/5000) _
  rw [show 75000 = 5000 * 15 by decide,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h _

private theorem amplify (h : Data F T N) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hc : Contact x K 0) (hi : Contact x K i) (hlo : q0 ≤ oddCount x i + 100000000001)
    (hN : oddCount x i + 9000017 < N) (hv : 1/10000 ≤ b x i - K - base) :
    ∃ j, (2:ℝ)^15 * (1/10000) ≤ b x j - K - base := by
  have loop (n : ℕ) (hn : n ≤ 75000) : ∃ j, i ≤ j ∧ oddCount x j ≤ oddCount x i + 120*n ∧
      Contact x K j ∧ growth^n * (1/10000) ≤ b x j - K - base := by
    induction n with
    | zero => exact ⟨i,le_rfl,by simp,hi,by simpa using hv⟩
    | succ n ih =>
      obtain ⟨j,hj,hu,ht,he⟩ := ih (by omega)
      have hlo' := odd_mono x hj
      have hp := contact_charge hf ht (by omega)
      obtain ⟨r,hr,hjr,hc',hinc⟩ := later_charge h hf hal hc
        (i := j) (by omega)
      refine ⟨r,hj.trans hjr,by omega,hc',?_⟩
      have hl : (1:ℝ) ≤ growth^n := one_le_pow₀ (by norm_num [growth])
      have he' : 1/10000 ≤ b x j - K - base :=
        (le_mul_of_one_le_left (by norm_num) hl).trans he
      rw [pow_succ',mul_assoc]
      refine (mul_le_mul_of_nonneg_left he (by norm_num [growth] : 0 ≤ growth)).trans ?_
      apply le_of_mul_le_mul_left _ ell_pos
      have hlow := mul_le_mul_of_nonneg_left he' ell_pos.le
      have hη := eta_upper
      unfold eps at hη
      unfold growth
      linarith only [hp,hinc,hlow,hη,ell_pos]
  obtain ⟨j,_,_,_,he⟩ := loop 75000 le_rfl
  exact ⟨j,(mul_le_mul_of_nonneg_right doubled (by norm_num)).trans he⟩

/-- The fixed corridor is strictly narrower than the original comb specification. -/
theorem window_upper (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x)
    (hal : (Q:ℤ) ∣ K) (hb : b x 0 < (K:ℝ) + beta)
    (hlo : q0 ≤ oddCount x i + 100000000001) (hN : oddCount x i + 9000136 < N) :
    b x i < (K:ℝ) + 121/1000 := by
  have hc := initial hu hf hb
  obtain ⟨j,hj,hj',ht⟩ := nearby h hf hal hc i (by omega)
  have hs : oddCount x j ≤ oddCount x i + 119 := by
    have he := oddCount_add x i (j-i)
    rw [Nat.add_sub_of_le hj] at he
    have := odd_bound (shortcut^[i] x) (j-i)
    omega
  have hs' : (oddCount x j:ℝ) ≤ (oddCount x i:ℝ) + 119 := by exact_mod_cast hs
  have hl := loss hf hj
  have hm := odd_mono x hj
  by_contra! hbad
  have hv : 1/10000 ≤ b x j - K - base := by
    unfold eps at hl
    unfold base
    linarith only [hbad,hl,hs']
  obtain ⟨t,he⟩ := amplify h hf hal hc ht (by omega) (by omega) hv
  have h₀ := lower hu hf 0
  have h₁ := upper h hu hf (Nat.zero_le t)
  unfold beta at h₁ hb
  norm_num [base] at he
  linarith only [h₀,h₁,hb,he]

#print axioms window_upper
end
end Winding.Slope.Bounded
