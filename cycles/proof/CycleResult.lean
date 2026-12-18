import Bridge

/-!
# A period bound from seven finite return tests

This is the device-independent statement. Each local test is a bounded
comparison on integers. The separate theorem in Bridge accepts the
job-by-job implementation predicates used for the archived run.
-/

namespace Collatz
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts
open Winding.SlopeProducts.Deadline
open Winding.Slope.Bounded.Eight (RowsFrom cycle_rate_from)
open Winding.SlopeProducts.Deadline.Eighth.Left.Receipt (states visits)

/-- Selection and return test on a rectangular range of local indices.
Both intervals include the left endpoint and exclude the right endpoint. -/
def TestRange (table : ℕ → ℕ) (lo hi bottom top : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ b, bottom ≤ b → b < top →
    let m := sample (upper table i) b
    Slope.LocalPass Eval.head.get Slope.local12 m 10 →
      ∃ j ≤ 2048, shortcut^[j] (decode m) < 2^48

/-- The letters correspond to the batches in jobs.csv. In G, row indices
restart at zero for each of four consecutive blocks. -/
structure ReturnChecks : Prop where
  A : ByTime 2048
  B : TestRange Cert.table 0 550000006000017 47 101
  C : TestRange Double.table 6000017 550000006000017 47 101
  D : TestRange Third.table 6000017 550000005500016 47 101
  E : TestRange Fourth.table 5500016 550000005500016 47 101
  F : TestRange Mix.Lead.table 0 323918557278749 63 104
  G : ∀ b : Mix.Block, TestRange (Mix.table b) 0 (Mix.count b) 63 104

private theorem cell {table : ℕ → ℕ} {lo hi bottom top i : ℕ}
    (r : TestRange table lo hi bottom top) (hl : lo ≤ i) (hu : i < hi) :
    ∀ b, bottom ≤ b → b < top →
      Slope.LocalCell Eval.head.get Slope.local12 (sample (upper table i) b) := by
  intro b hb he
  refine ⟨10, by decide, le_rfl, ?_⟩
  intro pass
  obtain ⟨j, hj, ret⟩ := r i hl hu b hb he pass
  exact ⟨j, by omega, ret⟩

private theorem first_rows (tests : ReturnChecks) :
    Slope.Bounded.Rows Eval.head.get Slope.local12 2200000005500016 := by
  intro t ht
  by_cases b : t < 550000006000017
  · obtain ⟨hf,hm⟩ := Cert.concrete_row (z := t) b
    exact ⟨_,hf,hm,fun _ hl hu => Or.inr (Or.inr (cell tests.B (Nat.zero_le t) b _ hl hu))⟩
  by_cases c : t < 1100000006000017
  · let z := t - Double.shift
    have hz : z < Slope.count := by unfold z Double.shift Slope.count; omega
    obtain ⟨hf,hm⟩ := Double.concrete_row hz
    rw [show z + Double.shift = t by unfold z Double.shift; omega] at hm
    have hlz : 6000017 ≤ z := by unfold z Double.shift; omega
    exact ⟨_,hf,hm,fun _ hl hu => Or.inr (Or.inr (cell tests.C hlz hz _ hl hu))⟩
  by_cases d : t < 1650000005500016
  · let z := t - Third.shift
    have hz : z < 550000005500016 := by unfold z Third.shift; omega
    obtain ⟨hf,hm⟩ := Third.concrete_row (z := z) (by unfold Slope.count; omega)
    rw [show z + Third.shift = t by unfold z Third.shift; omega] at hm
    have hlz : 6000017 ≤ z := by unfold z Third.shift; omega
    exact ⟨_,hf,hm,fun _ hl hu => Or.inr (Or.inr (cell tests.D hlz hz _ hl hu))⟩
  let z := t - Fourth.shift
  have hz : z < 550000005500016 := by unfold z Fourth.shift; omega
  obtain ⟨hf,hm⟩ := Fourth.concrete_row (z := z) (by unfold Slope.count; omega)
  rw [show z + Fourth.shift = t by unfold z Fourth.shift; omega] at hm
  have hlz : 5500016 ≤ z := by unfold z Fourth.shift; omega
  exact ⟨_,hf,hm,fun _ hl hu => Or.inr (Or.inr (cell tests.E hlz hz _ hl hu))⟩

private theorem last_rows (tests : ReturnChecks) :
    RowsFrom 2200000005500000 Eval.head.get Slope.local12 := by
  intro t hl hu
  by_cases g : Slope.Bounded.Eight.first ≤ t
  · obtain ⟨b,z,hz,rfl⟩ := Mix.locate g hu
    obtain ⟨hf,hm⟩ := Mix.row_mantissa8 b hz
    exact ⟨_,hf,hm,cell (tests.G b) (Nat.zero_le _) hz⟩
  let z := t - Mix.Lead.origin
  have hz : z < Mix.Lead.count := by
    unfold Slope.Bounded.Eight.first at g
    unfold z Mix.Lead.count Mix.Lead.origin
    omega
  obtain ⟨hf,hm⟩ := Mix.Lead.row hz
  rw [show z + Mix.Lead.origin = t by unfold z Mix.Lead.origin; omega] at hm
  exact ⟨_,hf,hm,cell tests.F (Nat.zero_le _) hz⟩

variable {x n : ℕ}

/-- A finite verification of small starts and the return checks imply the
upper ratio for any positive nontrivial ordinary return. -/
theorem halving_bound (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    (n - oddSteps x n) * 4300088629776831 ≤ oddSteps x n * 6815479227973696 := by
  obtain ⟨floor48,cond⟩ := Slope.Bounded.Eight.of_descent small
  have hm := (mixed_iff _ _ _).mp (mixed_by (weaken tests.A (by decide : 2048 ≤ 100000)))
  have data := Slope.Bounded.certified floor48 hm (first_rows tests)
  rw [states] at closed
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hx hn closed other
  have h := cycle_rate_from data (by decide : 2200000005500000 + 16 ≤ 2200000005500016)
    (by decide) (last_rows tests) cond C ho hnt
  rw [visits,hodd,← he,Nat.add_sub_cancel_left]
  norm_num [Slope.Bounded.Eight.period,Slope.Bounded.Eight.steps] at h
  exact_mod_cast h

/-- Ordinary steps count the odd operation and its first halving separately. -/
theorem cycle_length (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    4300088629776831 ≤ oddSteps x n ∧
    6815479227973696 ≤ n - oddSteps x n ∧
    11115567857750527 ≤ n :=
  period hn closed (halving_bound small tests hx hn closed other)

set_option maxHeartbeats 900000 in
/-- The two integer coordinates constrain both counts, even for long returns.
The second comparison is the rational (P + 4p) / (Q + 4q) below log₂ 3. -/
theorem count_coordinates (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    ∃ u v : ℕ, 1 ≤ u ∧ v < 4 * u ∧
      oddSteps x n = 4300088629776831 * u + 483615324366283 * v ∧
      n - oddSteps x n = 6815479227973696 * u + 766512153894657 * v := by
  have upper := halving_bound small tests hx hn closed other
  rw [states] at closed
  obtain ⟨k,w,a,C,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  have lo := lower_rate (p := 9881527843552324) (q := 6234549927241963) C (by decide)
    (show (9881527843552324 : ℝ) * Real.log 2 ≤ 6234549927241963 * Real.log 3 by
      linarith only [hu₂,hl₃])
  rw [visits, ho, ← he, Nat.add_sub_cancel_left] at upper ⊢
  have h₁ : k * 766512153894657 < clock k a * 483615324366283 := by omega
  refine ⟨clock k a * 483615324366283 - k * 766512153894657,
    k * 6815479227973696 - clock k a * 4300088629776831, ?_⟩
  omega

/-- There are only four possible count pairs below twice the lower bound.
No existence claim is made for any of the four pairs. -/
theorem first_four (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (short : n < 2 * 11115567857750527) :
    ∃ v : ℕ, v < 4 ∧ oddSteps x n = 4300088629776831 + 483615324366283 * v ∧
      n = 11115567857750527 + 1250127478260940 * v := by
  obtain ⟨u,v,hu,hv,hk,hh⟩ := count_coordinates small tests hx hn closed other
  have le : oddSteps x n ≤ n := by
    rw [states] at closed
    obtain ⟨k,_,_,_,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
    rw [visits, ho, ← he]
    exact Nat.le_add_right _ _
  have total : n = 11115567857750527 * u + 1250127478260940 * v := by
    calc
      n = oddSteps x n + (n - oddSteps x n) := (Nat.add_sub_of_le le).symm
      _ = _ := by rw [hh, hk]; ring
  have hu₁ : u = 1 := by
    by_contra hne
    have h₂ : 2 ≤ u := by omega
    apply (Nat.not_le_of_lt short)
    rw [total, Nat.mul_comm 2]
    exact (Nat.mul_le_mul_left _ h₂).trans (Nat.le_add_right _ _)
  subst u
  exact ⟨v, hv, by simpa only [Nat.mul_one] using hk,
    by simpa only [Nat.mul_one] using total⟩

#print axioms count_coordinates
#print axioms first_four
#print axioms halving_bound
#print axioms cycle_length
end Collatz
