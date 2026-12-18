import CycleResult
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Candidate lengths through 200 quadrillion ordinary steps

The two coefficients in the length are N = P + Q and S = p + q.
For a given u, the ratio test requires v < 4u. The length cutoff
also requires v < 9(18 - u). Both restrictions are exact in this range.
-/

namespace Collatz.Candidates

def rows : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range 18).sigma fun u => Finset.range (min (4*u) (9*(18-u)))

def steps (a : Σ _ : ℕ, ℕ) : ℕ :=
  11115567857750527 * a.1 + 1250127478260940 * a.2

def lengths : Finset ℕ := rows.image steps

private theorem in_range {u v : ℕ}
    (h : 11115567857750527*u + 1250127478260940*v ≤ 200000000000000000) :
    u < 18 ∧ v < 9*(18-u) := by
  have hu : u < 18 := by linarith
  have h' : u ≤ 17 := by omega
  have ht : v + 9*u < 162 := by linarith only [h,h']
  omega

/-- Multiplication by q recovers the row index modulo S. -/
private theorem index {N S q Q a b : ℕ} (det : q*N = 1 + S*Q) (h : a < S) :
    q*(N*a + S*b) % S = a := by
  rw [show q*(N*a + S*b) = a + S*(Q*a+q*b) by
    rw [Nat.mul_add, ← Nat.mul_assoc, det]
    ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private theorem inject {N S q Q a b i j : ℕ} (det : q*N = 1 + S*Q)
    (ha : a < S) (hi : i < S) (eq : N*a + S*b = N*i + S*j) :
    a = i ∧ b = j := by
  have e := congrArg (fun x : ℕ => q*x % S) eq
  change q*(N*a + S*b) % S = q*(N*i + S*j) % S at e
  rw [index det ha, index det hi] at e
  subst i
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_le a |>.trans_lt ha)
    (Nat.add_left_cancel eq)⟩

private theorem distinct : Set.InjOn steps rows := by
  rintro ⟨u,v⟩ hx ⟨i,j⟩ hy e
  have hu : u < 18 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  have hi : i < 18 := Finset.mem_range.mp (Finset.mem_sigma.mp hy).1
  have hb : 18 ≤ 1250127478260940 := by decide
  have det : (483615324366283:ℕ)*11115567857750527 =
      1 + 1250127478260940*4300088629776831 := by decide
  obtain ⟨rfl,rfl⟩ := inject (b := v) (j := j) det (hu.trans_le hb) (hi.trans_le hb) e
  rfl

/-- This counts distinct possible lengths, not cycles. -/
theorem card : lengths.card = 447 := by
  rw [lengths, Finset.card_image_of_injOn distinct, rows, Finset.card_sigma]
  simp only [Finset.card_range]
  norm_num [Finset.sum_range_succ]

open Winding Winding.Shift
open Winding.SlopeProducts.Deadline.Eighth.Left.Receipt (states visits)

/-- Every nontrivial positive return in the stated window belongs to the list. -/
theorem membership {x n : ℕ} (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (cap : n ≤ 200000000000000000) :
    n ∈ lengths := by
  obtain ⟨u,v,_,hv,hk,hh⟩ := count_coordinates small tests hx hn closed other
  have le : oddSteps x n ≤ n := by
    rw [states] at closed
    obtain ⟨k,_,_,_,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
    rw [visits, ho, ← he]
    exact Nat.le_add_right _ _
  have total : n = 11115567857750527 * u + 1250127478260940 * v := by
    calc
      n = oddSteps x n + (n - oddSteps x n) := (Nat.add_sub_of_le le).symm
      _ = _ := by rw [hh,hk]; ring
  rw [total] at cap
  obtain ⟨hu,hl⟩ := in_range cap
  exact Finset.mem_image.mpr ⟨⟨u,v⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr (lt_min hv hl)⟩, total.symm⟩

#print axioms card
#print axioms membership
end Collatz.Candidates
