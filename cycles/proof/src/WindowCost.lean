import OpenEndpoints

/-!
# The clock error up to a first drop

Nothing is assumed beyond the last observed shortcut. The one initial
step puts us in a unit class. The remaining unpriced suffix is shorter
than the horizon of the local comparison.
-/
namespace Winding.History.OpenPath.First
open Shift Real Finset
noncomputable section

def Stays (x t : ℕ) : Prop := ∀ i ≤ t, x ≤ shortcut^[i] x

def ReturnRule (D : ℕ) : Prop :=
  ∀ w : ℕ, w%3 ≠ 0 → (∀ i ≤ D, 2^60 ≤ shortcut^[i] w) →
    ∃ j, 1 ≤ j ∧ j ≤ 120 ∧ Good w j

def EndRule : Prop :=
  ∀ w : ℕ, w%3 ≠ 0 → 2^60 ≤ w → -potential w < 1650 / (w : ℝ)

variable {x t w i D : ℕ}

theorem start_odd (hx : 1 < x) (ht : 0 < t) (hs : Stays x t) : x%2 = 1 := by
  have h := hs 1 ht
  rw [Function.iterate_one,shortcut] at h
  split at h <;> omega

theorem start_unit (hx : 1 < x) (ht : 0 < t) (hs : Stays x t) : shortcut x % 3 ≠ 0 := by
  have ho := start_odd hx ht hs
  rw [shortcut,ite_eq_right (by omega : ¬x%2 = 0)]
  omega

/-- This coarse estimate is only used on the two ends. -/
theorem charge (hx : 0 < x) (hw : x ≤ w) :
    g w ≤ 1/(3*(x : ℝ)) := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ w := by exact_mod_cast hw
  have hw' := h.trans_le h'
  unfold g
  split
  · apply le_trans (log_le_sub_one_of_pos (by positivity))
    rw [add_comm (1:ℝ),add_sub_cancel_right]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [h'])
  · positivity

theorem end_charge (hx : 0 < x) (hs : ∀ j < i, x ≤ shortcut^[j] w) :
    C w i ≤ (i : ℝ)/(3*x) := by
  have h : (∑ j ∈ range i, g (shortcut^[j] w)) ≤ ∑ _j ∈ range i, 1/(3*(x : ℝ)) :=
    sum_le_sum fun j hj => charge hx (hs j (mem_range.mp hj))
  refine (sub_le_self _ (mul_nonneg eta_pos.le (Nat.cast_nonneg _))).trans (h.trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div]

theorem last_good (hd : 120 ≤ D) (rule : ReturnRule D) (hw : w%3 ≠ 0)
    (hs : ∀ i ≤ t, 2^60 ≤ shortcut^[i] w) :
    ∃ i, i ≤ t ∧ t < i+D ∧ Good w i := by
  suffices step : ∀ n : ℕ, n+D ≤ t+1 →
      ∃ i, n ≤ i ∧ i < n+120 ∧ Good w i by
    by_cases h : t < D
    · exact ⟨0,by omega,by omega,good_zero w⟩
    obtain ⟨i,hi,hj,hg⟩ := step (t+1-D) (by omega)
    exact ⟨i,by omega,by omega,hg⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,le_rfl,by omega,good_zero w⟩
  | succ n ih =>
    intro h
    obtain ⟨i,hi,hj,hg⟩ := ih (by omega)
    by_cases hh : n+1 ≤ i
    · exact ⟨i,hh,by omega,hg⟩
    have hf : ∀ s ≤ D, 2^60 ≤ shortcut^[s] (shortcut^[i] w) := by
      intro s hs'
      rw [← Function.iterate_add_apply]
      exact hs _ (by omega)
    obtain ⟨j,h₁,h₂,h₃⟩ := rule _ (unit_forward hw i) hf
    exact ⟨i+j,by omega,by omega,good_add hg h₃⟩

theorem prefix_charge (end_rule : EndRule) (hx : 2^60 ≤ x)
    (hw : w%3 ≠ 0) (hw' : x ≤ w) (hi : Good w i) (hf : x ≤ shortcut^[i] w) :
    C w i < ell + 1650/(x : ℝ) := by
  let v := shortcut^[i] w
  have hh : (B v : ℝ) ≤ (B w:ℝ) + (P:ℝ)*oddCount w i - (Q:ℝ)*i := by
    change B v ≤ B w + P * oddCount w i - Q * (i:ℤ) at hi
    exact_mod_cast hi
  have hv := end_rule v (unit_forward hw i) (hx.trans hf)
  have he : C w i - potential w ≤ -potential v := by
    calc
      _ = log v - ell*((B w:ℝ) + (P:ℝ)*oddCount w i - (Q:ℝ)*i + 1) := by
        rw [cost_log (by omega : 0<w),potential]
        unfold v
        ring
      _ ≤ log v - ell*((B v:ℝ)+1) :=
        sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) ell_pos.le)
      _ = -potential v := by unfold potential; ring
  have hp := potential_upper hw (by omega : 2^48 ≤ w)
  have hwpos : (0:ℝ)<w := by exact_mod_cast (by omega : 0 < w)
  have ha : log (1-3/(2*(w:ℝ))) ≤ 0 := log_nonpos
    (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*(w:ℝ))).mpr (by
      have h : (2:ℝ)^60 ≤ w := by exact_mod_cast hx.trans hw'
      linarith only [h]))) (sub_le_self _ (by positivity))
  have hpos : (0:ℝ)<x := by exact_mod_cast (by omega : 0 < x)
  have hle : 1650/(v:ℝ) ≤ 1650/(x:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hf)
  linarith only [he,hp,ha,hv,hle]

/-- The right side is independent of the length of the segment. -/
theorem clock_error (hd : 120 ≤ D) (rule : ReturnRule D) (end_rule : EndRule)
    (hx : 2^60 ≤ x) (ht : 0 < t) (hs : Stays x t) :
    C x t < ell + (4950+(D:ℝ))/(3*x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  let w := shortcut x
  have hu := start_unit (by omega : 1<x) (by omega : 0<1+n) hs
  have hw : ∀ i ≤ n, x ≤ shortcut^[i] w := by
    intro i hi
    have hl := hs (i+1) (by omega)
    rw [Function.iterate_succ_apply] at hl
    exact hl
  obtain ⟨i,hi,hj,hg⟩ := last_good hd rule hu
    (t := n) (fun j h => hx.trans (hw j h))
  have hc := prefix_charge end_rule hx hu (hw 0 (by omega)) hg (hw i hi)
  have h₁ := end_charge (w:=x) (i:=1) (by omega : 0<x)
    (fun j hj => hs j (by omega))
  have h₂ := end_charge (w:=shortcut^[i] w) (i:=n-i) (by omega : 0<x) (by
    intro j h
    rw [← Function.iterate_add_apply]
    exact hw _ (by omega))
  have sum := cost_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at sum
  rw [cost_add,Function.iterate_one]
  change C x 1 + C w n < _
  have hle : (1:ℝ) + ((n-i:ℕ):ℝ) ≤ D := by exact_mod_cast (by omega : 1+(n-i)≤D)
  have hpos : (0:ℝ)<x := by exact_mod_cast (by omega : 0 < x)
  have hr : (1:ℝ)/(3*x)+1650/x+((n-i:ℕ):ℝ)/(3*x) ≤ (4950+(D:ℝ))/(3*x) := by
    rw [show (1650:ℝ)/x = 4950/(3*x) by field_simp; ring, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hle]) (by positivity)
  rw [Nat.cast_one] at h₁
  linarith only [hc,h₁,h₂,sum,hr]

#print axioms start_odd
#print axioms end_charge
#print axioms last_good
#print axioms prefix_charge
#print axioms clock_error
end
end Winding.History.OpenPath.First
