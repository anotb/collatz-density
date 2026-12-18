import HistoryThreshold

/-!
# Heterogeneous coverage

The same integer source passes every conventional front and block
count, and every certified 16-step history front. Return checks can
therefore choose their profile separately in each grid cell.
-/
namespace Winding.History
open Shift

abbrev Table := ℕ → ℕ

/-- A single trace at the first rejected digit covers all larger digits. -/
def Reject (L r f : ℕ) (a : Trace) : Prop :=
  Match L r a ∧
  2 * (coeff r L * initial f + 2048 * offset r L) < 2048 * weight L a

def Valid (L : ℕ) (F : Table) : Prop :=
  ∀ i < 2^(L-2), firstTable (4*i+3) L ≤ F i ∨ ∃ a, Reject L (4*i+3) (F i) a

def address (m L : ℕ) := m / 256 % 2^(L-2)

def HistoryPass (F : Table) (m L N : ℕ) : Prop :=
  mask15 (m % 256) = true ∧ keep8 (m / 256 % 64) = true ∧
  digit m < F (address m L) ∧ decode m % 3 ≠ 0 ∧
  DeviceKeep 3072 (decode m) (initial (digit m)) N

variable {L D z m N b r u : ℕ} {p q : ℤ} {Y U : ℝ} {F : Table}

theorem history_pass (hs : SmallDescent 48) (hq : 0 < q) (W : Witness p q D z Y)
    (hU : Encloses Y U) (hD : L ≤ D) (hL : 8 ≤ L) (hL' : L ≤ 24)
    (hn : N ≤ 10) (hv : Valid L F) :
    HistoryPass F (scaled U) L N := by
  obtain ⟨hz,hm,hb,ho,hz3,hk⟩ := pass_of_eligible
    (W.eligible (max L (12*N))) hU hL (le_max_left _ _) hn (le_max_right _ _)
  refine ⟨hm,hb,?_,hz3,hk⟩
  let i := address (scaled U) L
  have hi : i < 2^(L-2) := Nat.mod_lt _ (by positivity)
  rcases hv i hi with h | ⟨a,ha,ht⟩
  · exact ho.trans_le h
  by_contra! hf
  have hwi : z % 2^L = 4*i+3 := by
    rw [← hz,decode,first_index _ _ (by omega)]
    rfl
  obtain ⟨_,hbyte,_,hd,_⟩ := rounded (W.eligible 0) hU
  have hdgt : digit (scaled U) ≤ 53 := by unfold digit; omega
  have bound := integer_price hs hq W hD hL' hwi ha (initial_bound hdgt hd).2
  have hcredit : initial (digit (scaled U)) ≤ initial (F i) := by
    change F i ≤ digit (scaled U) at hf
    unfold initial
    omega
  exact ht.not_ge (bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hcredit) _)))

def Common (z m : ℕ) : Prop :=
  decode m = z ∧
  (∀ L N, 8 ≤ L → N ≤ 10 → Pass m L N) ∧
  ∀ L N F, 8 ≤ L → L ≤ 16 → N ≤ 10 → Valid L F → HistoryPass F m L N

theorem common_pass (hs : SmallDescent 48) (hq : 0 < q)
    (W : Witness p q 16 z Y) (hU : Encloses Y U) : Common z (scaled U) := by
  refine ⟨(rounded (W.eligible 0) hU).2.2.1,?_,?_⟩
  · intro L N hL hn
    exact (pass_of_eligible (W.eligible (max L (12*N))) hU hL
      (le_max_left _ _) hn (le_max_right _ _)).2
  · intro L N F hL hD hn hv
    exact history_pass hs hq W hU hD hL (by omega) hn hv

variable {k B Q : ℕ} {x a : ℕ → ℕ}

theorem common_source (C : Cycle k x a) (ho : ∀ i < k, x i%2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48) (hq : 0 < Q)
    (hcap : Cap p Q B) (hb : B ≤ 107) (h : (k : ℤ) * p < (clock k a : ℤ) * Q) :
    ∃ z b r : ℕ, z%3 ≠ 0 ∧ High z ∧ 47 ≤ b ∧ b < B ∧ r < Q ∧
      ∀ u, Mantissa Q r u → Common z (sample u b) := by
  have hq' : 0 < (Q : ℤ) := by exact_mod_cast hq
  obtain ⟨z,b,r,hb',hb'',hr,W⟩ := witness C ho hnt hs hq' hcap 16 h
  refine ⟨z,b,r,(W.eligible 0).2.1,W.high,hb',hb'',by exact_mod_cast hr,?_⟩
  intro u hu
  rw [sample_eq u (by omega)]
  exact common_pass hs hq' W (point_encloses hq hu (by omega))

/-- Descent from the original start, including guard and residual cases. -/
def Cleared (m : ℕ) : Prop := ∃ t ≤ 100000, shortcut^[t] (decode m) < 2^48

def OldCell (m : ℕ) : Prop :=
  ∃ L N, 12 ≤ L ∧ L ≤ 24 ∧ 2 ≤ N ∧ N ≤ 10 ∧ (Pass m L N → Cleared m)

def NewCell (F : Table) (m : ℕ) : Prop :=
  ∃ N, 2 ≤ N ∧ N ≤ 10 ∧ (HistoryPass F m 16 N → Cleared m)

def Mixed (B Q : ℕ) (F : Table) : Prop :=
  ∀ r < Q, ∃ u < 2^128, Mantissa Q r u ∧
    ∀ b, 47 ≤ b → b < B → OldCell (sample u b) ∨ NewCell F (sample u b)

theorem mixed_rate (C : Cycle k x a) (ho : ∀ i < k, x i%2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48) (hq : 0 < Q)
    (hcap : Cap p Q B) (hb : B ≤ 107) (hv : Valid 16 F) (hm : Mixed B Q F) :
    (clock k a : ℤ) * Q ≤ (k : ℤ) * p := by
  by_contra! h
  obtain ⟨z,b,r,_,hz,hb',hb'',hr,hw⟩ := common_source C ho hnt hs hq hcap hb h
  obtain ⟨u,_,hu,scan⟩ := hm r hr
  obtain ⟨he,old,new⟩ := hw u hu
  have hc : Cleared (sample u b) := by
    rcases scan b hb' hb'' with ⟨L,N,hL,_,_,hn,ha⟩ | ⟨N,_,hn,ha⟩
    · exact ha (old L N (by omega) hn)
    · exact ha (new 16 N F (by decide) le_rfl hn hv)
  obtain ⟨t,_,ht⟩ := hc
  rw [he] at ht
  exact ht.not_ge (hz t)

#print axioms history_pass
#print axioms common_pass
#print axioms common_source
#print axioms mixed_rate
end Winding.History
