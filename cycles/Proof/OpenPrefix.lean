module

public import Proof.OpenGrowth

@[expose] public section

/-!
# The cost of an arbitrary shortcut prefix of a nonsettling unit

Use the next good endpoint. The maximum extra distance is 119,
so the proof gives 600119η in the upper bound.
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

end
end Winding.History.OpenPath
