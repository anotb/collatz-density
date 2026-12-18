import BoundedClock

/-! The first sweep alone forces a plateau once in the first 27 alignments. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x i N : ℕ} {K : ℤ} {F T : Table}

private theorem ready_plateau (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) :
    ∃ K c, Ready x K c ∧ ∀ j, oddCount x j ≤ c+q0 → K ≤ D x j := by
  by_contra! hn
  obtain ⟨c,hc,hr⟩ := ready_start x
  have loop (m : ℕ) : Ready x (D x 0 - m) (c+m*q0) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,sub_zero,zero_mul,add_zero] using hr
    | succ m ih =>
      rw [Nat.cast_succ,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
      exact ready_next ih (p := p0) (by decide) (hn _ _ ih)
  obtain ⟨i,hi,hd⟩ := (loop 27).2
  have h₀ := lower hu hf 0
  have h₁ := loss hf (Nat.zero_le i)
  have h₂ := upper h hu hf (le_refl i)
  have hi' : (oddCount x i:ℝ) ≤ Q + 27*(q0:ℝ) := by
    exact_mod_cast (show oddCount x i ≤ Q + 27*q0 by omega)
  have hd' : (D x i:ℝ) ≤ (D x 0:ℝ) - 27 := by exact_mod_cast hd
  norm_num [eps,beta,Q,q0] at hi' h₁ h₂
  have hi'' : (oddCount x i:ℝ) ≤ 13488779792736208 := by exact_mod_cast hi'
  linarith only [h₀,h₁,h₂,hi'',hd']

theorem plateau (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) :
    ∃ i K, (Q:ℤ) ∣ K ∧ b (shortcut^[i] x) 0 < (K:ℝ) + beta ∧
      ∀ j, oddCount (shortcut^[i] x) j ≤ q0 → K ≤ D (shortcut^[i] x) j := by
  obtain ⟨K,c,hr,hp⟩ := ready_plateau h hu hf
  obtain ⟨i,hi,ha,hb⟩ := rebase h hu hf hr
  refine ⟨i,_,ha,hb,?_⟩
  intro j hj
  have hl := hp (i+j) (by rw [oddCount_add,hi]; omega)
  rw [D_add] at hl
  omega

theorem window_lower (hu : x%3 ≠ 0) (hf : High x)
    (hp : ∀ j, oddCount x j ≤ q0 → K ≤ D x j)
    (hi : oddCount x i ≤ q0 + 500000000) :
    (K:ℝ) - 1/1000000 ≤ b x i := by
  have bound (j : ℕ) (hj : oddCount x j ≤ q0) : (K:ℝ) ≤ b x j :=
    (show (K:ℝ) ≤ D x j by exact_mod_cast hp j hj).trans (lower hu hf j)
  by_cases he : oddCount x i ≤ q0
  · linarith only [bound i he]
  obtain ⟨j,hj⟩ := odd_at hf q0
  have hji : j ≤ i := by
    by_contra! hbad
    have := odd_mono x hbad.le
    omega
  have hl := loss hf hji
  have hd : (oddCount x i:ℝ) ≤ (oddCount x j:ℝ) + 500000000 := by
    exact_mod_cast (show oddCount x i ≤ oddCount x j + 500000000 by omega)
  unfold eps at hl
  linarith only [bound j hj.le,hl,hd]

#print axioms plateau
#print axioms window_lower
end
end Winding.Slope.Bounded
