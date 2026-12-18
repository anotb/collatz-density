import WindowCost
import FiniteReturn
import FirstRate

/-!
# First coefficient crossings and a pair of adjacent fractions

The comparison applies to finite segments. The endpoint may be the
last point before the trajectory settles, and no recurrence is assumed.
-/
namespace Winding.History.OpenPath.First
open Shift Real
noncomputable section

def Failure (x t : ℕ) : Prop :=
  1 < x ∧ 0 < t ∧ 3^oddCount x t < (2 : ℕ)^t ∧ Stays x t

def Agreement (A : ℕ) : Prop := ∀ x ≤ A, ∀ t, ¬Failure x t

variable {x t D : ℕ}

theorem end_rule : EndRule :=
  fun _ hu hh => FiniteWindow.potential_lower hu hh

theorem standard_rule (hm : Mixed 97 Q Eval.head.get) : ReturnRule 100000 :=
  fun _ hw hf => FiniteWindow.certified hm hw hf

theorem short_rule (hm : FiniteWindow.FastMixed) : ReturnRule 4096 :=
  fun _ hw hf => FiniteWindow.certified4096 hm hw hf

theorem margin (h : 4950 + (D : ℝ) < 3*x*ell) (hx : 0<x) :
    (4950+(D:ℝ))/(3*x) < ell := by
  have hp : (0:ℝ)<x := by exact_mod_cast hx
  rw [div_lt_iff₀ (by positivity),mul_comm ell]
  exact h

theorem rate (hd : 120 ≤ D) (hr : ReturnRule D)
    (hx : 2^60 ≤ x) (ht : 0 < t) (hs : Stays x t)
    (hm : 4950 + (D:ℝ) < 3*x*ell) :
    (Q:ℤ)*t-P*oddCount x t < 2 := by
  have h₀ : 0<x := by omega
  have hlog := log_le_log (by exact_mod_cast h₀ : (0:ℝ)<x)
    (show (x:ℝ) ≤ shortcut^[t] x by exact_mod_cast hs t le_rfl)
  have he := clock_error hd hr end_rule hx ht hs
  rw [cost_log h₀] at he
  have h : (Q : ℝ)*t-(P:ℝ)*oddCount x t < 2 := by
    apply lt_of_mul_lt_mul_left _ ell_pos.le
    rw [← neg_sub ((Q:ℝ)*t) ((P:ℝ)*oddCount x t), mul_neg, sub_neg_eq_add] at he
    have h₁ : ell*((Q:ℝ)*t - (P:ℝ)*oddCount x t) ≤
        log (shortcut^[t] x) - log x + ell*((Q:ℝ)*t - (P:ℝ)*oddCount x t) :=
      le_add_of_nonneg_left (sub_nonneg.mpr hlog)
    rw [mul_two]
    exact (h₁.trans_lt he).trans (by gcongr; exact margin hm h₀)
  exact_mod_cast h

theorem standard_margin (hx : 28000000000000000000 < x) :
    4950+(100000:ℝ) < 3*x*ell := by
  have h : (28000000000000000000:ℝ) < x := by exact_mod_cast hx
  have ha := mul_lt_mul_of_pos_right h ell_pos
  have hb := log_intervals.1
  unfold ell Q at ha ⊢
  linarith only [ha,hb]

theorem short_margin (hx : 2^61 ≤ x) :
    4950+(4096:ℝ) < 3*x*ell := by
  have h : (2:ℝ)^61 ≤ x := by exact_mod_cast hx
  have ha := mul_le_mul_of_nonneg_right h ell_pos.le
  have hb := log_intervals.1
  unfold ell Q at ha ⊢
  linarith only [ha,hb]

/-- Only these two pairs of dates remain below the third threshold. -/
def Alternatives (x t : ℕ) : Prop :=
  (oddCount x t = 378716745326851 ∧ t = 600251839738223) ∨
  (oddCount x t = 431166034846567 ∧ t = 683381996816440) ∨
  (809882780173418 ≤ oddCount x t ∧ 1283633836554663 ≤ t)

theorem above (hm : Mixed 97 Q Eval.head.get) (hx : 28000000000000000000 < x)
    (hf : Failure x t) : Alternatives x t :=
  FirstRate.alternatives hf.2.2.1
    (rate (by decide) (standard_rule hm) (by omega) hf.2.1 hf.2.2.2 (standard_margin hx))
    hf.2.1

theorem above_short (hm : FiniteWindow.FastMixed) (hx : 2^61 ≤ x)
    (hf : Failure x t) : Alternatives x t :=
  FirstRate.alternatives hf.2.2.1
    (rate (by decide) (short_rule hm) (by omega) hf.2.1 hf.2.2.2 (short_margin hx))
    hf.2.1

theorem all_inputs (hm : Mixed 97 Q Eval.head.get)
    (small : Agreement 28000000000000000000) (hf : Failure x t) :
    Alternatives x t := by
  apply above hm _ hf
  exact lt_of_not_ge (fun h => small x h t hf)

theorem first_bound (ha : Alternatives x t) :
    378716745326851 ≤ oddCount x t ∧ 600251839738223 ≤ t := by
  unfold Alternatives at ha
  omega

#print axioms end_rule
#print axioms standard_rule
#print axioms short_rule
#print axioms rate
#print axioms above
#print axioms above_short
#print axioms all_inputs
#print axioms first_bound
end
end Winding.History.OpenPath.First
