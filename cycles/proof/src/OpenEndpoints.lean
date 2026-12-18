import OpenPotential

/-!
# Good endpoints at bounded gaps

A local recrossing can be added to any earlier endpoint. Waiting
until the first odd input and then using the next endpoint guarantees
a new positive charge and at most 120 new odd inputs.
-/
namespace Winding.History.OpenPath
open Shift Real Finset
noncomputable section

variable {x i j : ℕ} {F : Table}

theorem nonsettling_forward (h : Nonsettling x) (n : ℕ) :
    Nonsettling (shortcut^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro ⟨s,hs⟩
    let u := shortcut^[n] x
    have step : ∃ t, ordinary^[t] u = shortcut u := by
      by_cases he : u%2 = 0
      · exact ⟨1, by rw [Function.iterate_one,ordinary,shortcut,ite_eq_left he,ite_eq_left he]⟩
      have hp : (3*u+1)%2 = 0 := by omega
      exact ⟨2,by
        change ordinary (ordinary u) = shortcut u
        simp only [ordinary,shortcut,ite_eq_right he,ite_eq_left hp]⟩
    obtain ⟨t,ht⟩ := step
    apply ih
    exact ⟨s+t, by change ordinary^[s+t] u = 1; rw [Function.iterate_add_apply,ht]; exact hs⟩

def Good (x i : ℕ) : Prop := B (shortcut^[i] x) ≤ score B P Q x i

theorem good_zero (x : ℕ) : Good x 0 := by simp [Good,score]

theorem good_add (hi : Good x i) (hj : Good (shortcut^[i] x) j) : Good x (i+j) := by
  have he : shortcut^[i+j] x = shortcut^[j] (shortcut^[i] x) := by
    rw [Nat.add_comm,Function.iterate_add_apply]
  unfold Good at hi hj ⊢
  rw [score_add,he]
  exact hj.trans (sub_le_sub (add_le_add hi le_rfl) le_rfl)

theorem next_good (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hx : x%3 ≠ 0) (hn : Nonsettling x) (m : ℕ) :
    ∃ i, m ≤ i ∧ i < m+120 ∧ Good x i := by
  induction m with
  | zero => exact ⟨0,le_rfl,by decide,good_zero x⟩
  | succ m ih =>
    obtain ⟨i,h₁,h₂,hi⟩ := ih
    by_cases h : m+1 ≤ i
    · exact ⟨i,h,by omega,hi⟩
    obtain ⟨j,hj,hj',hg⟩ := recross hs hv hm (unit_forward hx i) (nonsettling_forward hn i)
    exact ⟨i+j,by omega,by omega,good_add hi hg⟩

theorem first_odd (hx : 0 < x) :
    ∃ a, shortcut^[a] x % 2 = 1 ∧ shortcut^[a] x ≤ x ∧ oddCount x a = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ho : x%2 = 1
    · exact ⟨0,ho,le_rfl,oddCount_zero x⟩
    have he : x%2 = 0 := by omega
    have ht : shortcut x = x/2 := by rw [shortcut,ite_eq_left he]
    obtain ⟨a,ha,hb,hc⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨a+1,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply,ht,ha]
    · rw [Function.iterate_succ_apply,ht]; omega
    · rw [Nat.add_comm,oddCount_add,oddCount_one,he,Function.iterate_one,ht,hc]

theorem next_charge (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hx : x%3 ≠ 0) (hn : Nonsettling x) :
    ∃ j, 0 < j ∧ Good x j ∧
      1/(3*(x:ℝ)+1) - 120*eta ≤ C x j := by
  obtain ⟨a,ho,hw,he⟩ := first_odd (show 0<x by omega)
  obtain ⟨j,h₁,h₂,hj⟩ := next_good hs hv hm hx hn (a+1)
  have ht : oddCount x j ≤ 120 := by
    have h := oddCount_add x a (j-a)
    rw [Nat.add_sub_of_le (by omega),he,zero_add] at h
    rw [h]
    exact (odd_bound _ _).trans (by omega)
  have hw' : (shortcut^[a] x : ℝ) ≤ x := by exact_mod_cast hw
  have hp : 1/(3*(x:ℝ)+1) ≤ g (shortcut^[a] x) :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ)<3*shortcut^[a] x+1)
      (by linarith only [hw'])).trans (odd_charge ho)
  have hsum : g (shortcut^[a] x) ≤ ∑ t ∈ range j, g (shortcut^[t] x) :=
    single_le_sum (f := fun t => g (shortcut^[t] x)) (fun _ _ => g_nonneg _)
      (mem_range.mpr h₁)
  refine ⟨j,by omega,hj,sub_le_sub (hp.trans hsum) ?_⟩
  rw [mul_comm eta]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) eta_pos.le

#print axioms nonsettling_forward
#print axioms good_add
#print axioms next_good
#print axioms first_odd
#print axioms next_charge
end
end Winding.History.OpenPath
