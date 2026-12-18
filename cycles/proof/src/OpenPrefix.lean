import OpenGrowth

/-!
# The cost of an arbitrary shortcut prefix of a nonsettling unit

Use the next good endpoint. The maximum extra distance is 119,
so the proof gives 600119η and in particular the stated 600120η.
-/
namespace Winding.History.OpenPath
open Shift Finset Real
noncomputable section

variable {x : ℕ} {F : Table}

theorem any_prefix (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hx : x%3 ≠ 0) (hn : Nonsettling x) (i : ℕ) :
    C x i < potential x + 600119*eta := by
  obtain ⟨j,hj,hj',hg⟩ := next_good hs hv hm hx hn i
  have hgood := endpoint_excess hs hv hm hx hn hg
  have hsum := cost_add x i (j-i)
  rw [Nat.add_sub_of_le hj] at hsum
  have h₁ := cost_loss (shortcut^[i] x) (j-i)
  have h₂ : ((j-i : ℕ) : ℝ) ≤ 119 := by exact_mod_cast (show j-i ≤ 119 by omega)
  unfold excessAt at hgood
  linarith only [hgood,hsum,h₁,mul_le_mul_of_nonneg_right h₂ eta_pos.le]

theorem log_saving (hf : 2^48 ≤ x) : log (1 - 3/(2*(x:ℝ))) < 0 := by
  have hl := floor_real hf
  have hx : (0:ℝ) < x := by linarith only [hl]
  apply log_neg
  · exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith only [hl]))
  · exact sub_lt_self _ (by positivity)

theorem certified_sharp (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hx : x%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] x = 1) (i : ℕ) :
    C x i < ell + log (1 - 3/(2*(x:ℝ))) + 600119*eta := by
  exact (any_prefix hs Eval.head_valid hm hx hn i).trans_le
    (add_le_add (potential_upper hx (stays_high hs hx hn 0)) le_rfl)

/-- Equation (3), including the negative logarithm at the initial point. -/
theorem certified_prefix (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hx : x%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] x = 1) (i : ℕ) :
    C x i < potential x + 600120*eta ∧
    potential x + 600120*eta ≤ ell + log (1 - 3/(2*(x:ℝ))) + 600120*eta ∧
    ell + log (1 - 3/(2*(x:ℝ))) + 600120*eta < ell + 600120*eta := by
  have hf : 2^48 ≤ x := stays_high hs hx hn 0
  exact ⟨by linarith only [any_prefix hs Eval.head_valid hm hx hn i,eta_pos],
    add_le_add (potential_upper hx hf) le_rfl,
    by linarith only [log_saving hf]⟩

theorem certified_uniform (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hx : x%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] x = 1) (i : ℕ) :
    C x i < ell + 600120*eta := by
  obtain ⟨h₁,h₂,h₃⟩ := certified_prefix hs hm hx hn i
  exact (h₁.trans_le h₂).trans h₃

/-- The exact sum form can be used on a shortcut span of any length.
Only the odd inputs contribute. -/
theorem certified_sum (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hx : x%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] x = 1) (i : ℕ) :
    (∑ t ∈ range i, g (shortcut^[t] x)) <
      ell + log (1 - 3/(2*(x:ℝ))) + ((oddCount x i : ℝ) + 600119)*eta := by
  have h := certified_sharp hs hm hx hn i
  unfold C at h
  linarith only [h]

theorem certified_sum_uniform (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hx : x%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] x = 1) (i : ℕ) :
    (∑ t ∈ range i, g (shortcut^[t] x)) <
      ell + ((oddCount x i : ℝ) + 600120)*eta := by
  have h := certified_uniform hs hm hx hn i
  unfold C at h
  linarith only [h]

#print axioms any_prefix
#print axioms log_saving
#print axioms certified_sharp
#print axioms certified_prefix
#print axioms certified_uniform
#print axioms certified_sum
#print axioms certified_sum_uniform
end
end Winding.History.OpenPath
