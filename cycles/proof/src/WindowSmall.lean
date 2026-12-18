import WindowCrossing

/-!
# The short verified stopping-time range

The only external fact needed here is a bound on the time to an
actual strict decrease. A certificate of eventual convergence alone
does not give the advertised numerical deadline.
-/
namespace Winding.History.OpenPath.First
open Shift Real
noncomputable section

/-- This finite proposition is supplied by the stopping-time record table. -/
def RecordRange : Prop :=
  ∀ x : ℕ, 1 < x → x < 2^61 → ∃ i ≤ 1005, shortcut^[i] x < x

variable {x t k : ℕ}

/-- The lower neighbor 1054/665 gives a usable uniform separation. -/
theorem short_gap (hk : k ≤ 1005) (hc : (3 : ℕ)^k < 2^t) :
    (9:ℝ)/10000 < t * log 2 - k * log 3 := by
  obtain ⟨hl₂,hu₂,hl₃,hu₃⟩ := log_intervals
  have hc' : (3:ℝ)^k < 2^t := by exact_mod_cast hc
  have hl := log_lt_log (by positivity) hc'
  rw [log_pow,log_pow] at hl
  have hu : (1054:ℝ)*log 2 < 665*log 3 := by linarith only [hu₂,hl₃]
  have hn : 1054*k < 665*t := by
    by_contra! h
    have hr : 665*(t:ℝ) ≤ 1054*k := by exact_mod_cast h
    have ha := mul_le_mul_of_nonneg_right hr (log_pos (by norm_num : (1:ℝ)<2)).le
    have hb := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg k)
    linarith only [ha,hb,hl]
  have h₁ : (1:ℝ) ≤ 665*t-1054*k := by
    have h' : 1+1054*(k:ℝ) ≤ 665*t := by exact_mod_cast (by omega : 1+1054*k ≤ 665*t)
    linarith only [h']
  have h₂ := mul_le_mul_of_nonneg_right h₁ (log_pos (by norm_num : (1:ℝ)<2)).le
  have h₃ : (665:ℝ)*log 3-1054*log 2 < 1/20000 := by linarith only [hu₃,hl₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃.le (Nat.cast_nonneg k)
  have h₅ : (k:ℝ) ≤ 1005 := by exact_mod_cast hk
  linarith only [h₂,h₄,h₅,hl₂]

/-- The multiplier has moved more than all the additions can undo. -/
theorem short_impossible (hx : 2^19 ≤ x) (ht : t ≤ 1005)
    (hf : Failure x t) : False := by
  obtain ⟨hx',_,hc,hs⟩ := hf
  have h₀ : 0<x := by omega
  have h₁ : (2:ℝ)^19 ≤ x := by exact_mod_cast hx
  have h₂ : (t:ℝ) ≤ 1005 := by exact_mod_cast ht
  have h₃ : (0:ℝ)<x := by exact_mod_cast h₀
  have ha : C x t + eta * oddCount x t ≤ (t:ℝ)/(3*x) := by
    rw [C,sub_add_cancel]
    have h : (∑ i ∈ Finset.range t, g (shortcut^[i] x)) ≤
        ∑ _i ∈ Finset.range t, 1/(3*(x:ℝ)) :=
      Finset.sum_le_sum fun i hi => charge h₀ (hs i (Finset.mem_range.mp hi).le)
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div] at h
  have hb : (t:ℝ)/(3*x) < 8/10000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [h₁,h₂]
  have hd := short_gap ((odd_bound x t).trans ht) hc
  have he := log_le_log h₃
    (show (x:ℝ) ≤ shortcut^[t] x by exact_mod_cast hs t le_rfl)
  rw [cost_log h₀] at ha
  have hstep : log (shortcut^[t] x) - log x -
      ell*((P:ℝ)*oddCount x t-(Q:ℝ)*t) + ((P:ℝ)*ell-log 3)*oddCount x t =
      (log (shortcut^[t] x) - log x) + ((t:ℝ)*log 2 - oddCount x t * log 3) := by
    rw [← ell_mul]
    ring
  unfold eta at ha
  rw [hstep] at ha
  have h := (hd.trans_le (le_add_of_nonneg_left (sub_nonneg.mpr he))).trans_le ha
  exact (by norm_num : ¬(9:ℝ)/10000 < 8/10000) (h.trans hb)

theorem small_window (record : RecordRange) (hx : 2^19 ≤ x) (hu : x < 2^61)
    (hf : Failure x t) : False := by
  obtain ⟨i,hi,hdrop⟩ := record x hf.1 hu
  have h : t < i := lt_of_not_ge (fun h => hdrop.not_ge (hf.2.2.2 _ h))
  exact short_impossible hx (h.le.trans hi) hf

#print axioms short_gap
#print axioms short_impossible
#print axioms small_window
end
end Winding.History.OpenPath.First
