import OpenCost

/-!
# A bounded return inequality on any nonsettling unit trajectory

All admissions and clearance predicates come from the frozen
mixed-profile proof. No cycle or bound on the orbit is assumed.
-/
namespace Winding.History.OpenPath
open Shift

variable {L D N z w d : ℕ} {p q : ℤ} {Y U : ℝ} {F : Table}

theorem history_pass (hs : SmallDescent 48) (hq : 0 < q) (W : LocalWitness p q D z Y)
    (hU : Encloses Y U) (hD : L ≤ D) (hL : 8 ≤ L) (hL' : L ≤ 24)
    (hn : N ≤ 10) (hv : Valid L F) :
    HistoryPass F (scaled U) L N := by
  obtain ⟨hz,hm,hb,ho,hz3,hk⟩ := pass_of_eligible
    W.eligible hU hL (by omega) hn (by omega)
  refine ⟨hm,hb,?_,hz3,hk⟩
  let i := address (scaled U) L
  have hi : i < 2^(L-2) := Nat.mod_lt _ (by positivity)
  rcases hv i hi with h | ⟨a,ha,ht⟩
  · exact ho.trans_le h
  by_contra! hf
  have hwi : z % 2^L = 4*i+3 := by
    rw [← hz,decode,first_index _ _ (by omega)]
    rfl
  obtain ⟨_,hbyte,_,hd,_⟩ := rounded W.eligible hU
  have hdgt : digit (scaled U) ≤ 53 := by unfold digit; omega
  have bound := integer_price hs hq W hD hL' hwi ha (initial_bound hdgt hd).2
  have hcredit : initial (digit (scaled U)) ≤ initial (F i) := by
    change F i ≤ digit (scaled U) at hf
    unfold initial
    omega
  exact ht.not_ge (bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hcredit) _)))

theorem no_dominance {B₀ Q₀ : ℕ} (hs : SmallDescent 48) (hq : 0 < Q₀)
    (hcap : Cap p Q₀ B₀) (hb : B₀ ≤ 107) (hv : Valid 16 F) (hm : Mixed B₀ Q₀ F)
    (hz : z%3 ≠ 0) (hf : High z) (hc : Dominates (hgt Q₀) p Q₀ 16 z 120) : False := by
  have hq' : 0 < (Q₀ : ℤ) := by exact_mod_cast hq
  obtain ⟨b,r,hl,hu,hr,W⟩ := witness hq' hcap hz hf hc
  obtain ⟨u,_,hnum,scan⟩ := hm r (by exact_mod_cast hr)
  have hen := point_encloses hq hnum (show b ≤ 106 by omega)
  have he := (rounded W.eligible hen).2.2.1
  have hclear : Cleared (scaled (point u b)) := by
    have hcell := scan b hl hu
    rw [sample_eq u (by omega)] at hcell
    rcases hcell with ⟨L,N,hL,hL',_,hn,ha⟩ | ⟨N,_,hn,ha⟩
    · exact ha (pass_of_eligible W.eligible hen (by omega) (by omega) hn (by omega)).2
    · exact ha (history_pass hs hq' W hen le_rfl (by decide) (by decide) hn hv)
  obtain ⟨t,_,ht⟩ := hclear
  rw [he] at ht
  exact ht.not_ge (hf t)

abbrev Q : ℕ := 431166034846567
abbrev P : ℤ := 683381996816440
noncomputable def B : ℕ → ℤ := best (hgt Q) P Q 16

theorem cap97 : Cap P Q 97 := by
  obtain ⟨hl₂,_,_,hu₃⟩ := log_intervals
  norm_num [Cap,excess,P,Q]
  linarith only [hl₂,hu₃]

/-- A chosen optimal input using d steps leaves 120-d steps in the
window for the Bellman inequality. -/
theorem recross_by_history (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hw : w%3 ≠ 0) (hn : Nonsettling w) (ho : Optimal (hgt Q) P Q 16 w z d) :
    ∃ j : ℕ, 1 ≤ j ∧ d+j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j := by
  by_contra! h
  have hz := ho.1.1
  have hf := high_before hs hz ho.1.2.2 (stays_high hs hw hn)
  apply no_dominance hs (by decide) cap97 (by decide) hv hm hz hf
  apply selected hw ho
  intro j hj hj'
  exact h j hj hj'

theorem recross (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hw : w%3 ≠ 0) (hn : Nonsettling w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j := by
  obtain ⟨z,d,ho,_⟩ := best_spec (hgt Q) P Q 16 hw
  obtain ⟨j,hj,hj',he⟩ := recross_by_history hs hv hm hw hn ho
  exact ⟨j,hj,by omega,he⟩

theorem certified (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hw : w%3 ≠ 0) (hn : ¬ ∃ t, ordinary^[t] w = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  recross hs Eval.head_valid hm hw hn

#print axioms history_pass
#print axioms no_dominance
#print axioms cap97
#print axioms recross_by_history
#print axioms recross
#print axioms certified
end Winding.History.OpenPath
