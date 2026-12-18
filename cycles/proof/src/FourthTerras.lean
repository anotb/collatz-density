import FourthReset

/-!
# First coefficient crossing and first strict descent

The fourth moving grid gives the new numeric endpoint. The induction
uses the same choice of origin for all allowed levels, with each level
requiring its own complete prefix of the ideal rows.
-/
namespace Winding.History.OpenPath.ResetPrice.Levels
open Shift First FirstTilt Real SlopeOrigin Slope Reset Reset.Level
noncomputable section
variable {j x t w n N u v k : ℕ}

theorem price_bound (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (h : Run x w n k v) (hk : k = 431166034846567*u + 483615324366283*v)
    (hj : 3 ≤ j) (hj' : j ≤ 6) (hN : 550000000000000*j + 5500016 ≤ N) :
    j*u ≤ v+1 := by
  have hf := fun i hi => h.big.trans (h.stays i hi)
  have he : Ends n (oddCount w) (D w) (OnLine w) (B w) k v (s w) (Z x w n) (margin x) :=
    ⟨by simp [D],fun _ _ => Level.enter h.unit rfl,h.total,nonnegative h,preserved h,
      ticks h.big,old scan h,fine h⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h₃ : j = 3
    · subst j
      exact Triple.price_bound scan rows (by omega) h hk
    have hp := ih (j-1) (by omega) (by omega) (by omega) (by omega)
    have hh := family (r := (j:ℤ)-2) scan rows (by omega) (by omega)
      (by unfold width; omega) h.unit hf
    have prev : ((j:ℤ)-2+1)*u ≤ (v:ℤ)+1 := by
      rw [show (j:ℤ)-2+1 = ((j-1:ℕ):ℤ) by omega]
      exact_mod_cast hp
    have hb := he.step hh hk prev
    rw [sub_add_cancel] at hb
    exact_mod_cast hb

theorem geometry (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hj : 3 ≤ j) (hj' : j ≤ 6) (hN : 550000000000000*j + 5500016 ≤ N)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧ j*u ≤ v+1 ∧
      oddCount x t = 431166034846567*u + 483615324366283*v ∧
      t = 683381996816440*u + 766512153894657*v := by
  have hx : 2^64 ≤ x := by
    by_contra! hb
    exact small x (by omega) t hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf.2.1
  change Failure x (1+n) at hf
  obtain ⟨u,v,hu,hk,ht⟩ := cone scan rows (by omega) small hf
  have hr := from_start hx hf (reconstruct hk ht)
  exact ⟨u,v,hu,price_bound scan rows hr hk hj hj' hN,hk,ht⟩

theorem determinant (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hj : 3 ≤ j) (hj' : j ≤ 6) (hN : 550000000000000*j + 5500016 ≤ N)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    (431166034846567 + 483615324366283*(j:ℤ)) * t -
      (683381996816440 + 766512153894657*(j:ℤ)) * oddCount x t ≤ 1 := by
  obtain ⟨u,v,_,hg,hk,ht⟩ := geometry scan rows hj hj' hN small hf
  have he : (431166034846567 + 483615324366283*(j:ℤ)) * t -
      (683381996816440 + 766512153894657*(j:ℤ)) * oddCount x t =
      ((j*u:ℕ):ℤ) - v := by
    rw [hk,ht]
    push_cast
    ring
  omega

theorem pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hj : 3 ≤ j) (hj' : j ≤ 6) (hN : 550000000000000*j + 5500016 ≤ N)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    (oddCount x t = 431166034846567 + 483615324366283*(j-1) ∧
       t = 683381996816440 + 766512153894657*(j-1)) ∨
    (431166034846567 + 483615324366283*j ≤ oddCount x t ∧
      683381996816440 + 766512153894657*j ≤ t) := by
  obtain ⟨u,v,hu,hg,hk,ht⟩ := geometry scan rows hj hj' hN small hf
  have hju := Nat.mul_le_mul_left j hu
  by_cases hv : v = j-1
  · have hu' : u = 1 := by
      by_contra! h
      have := Nat.mul_le_mul_left j (by omega : 2 ≤ u)
      omega
    left
    omega
  right
  omega

theorem agreement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hj : 3 ≤ j) (hj' : j ≤ 6) (hN : 550000000000000*j + 5500016 ≤ N)
    (small : Agreement (2^64-1)) (hx : 1 < x)
    (ht : t < 683381996816440 + 766512153894657*(j-1)) :
    CoefficientAt x t ↔ DropAt x t := by
  apply first_iff hx
  intro i hi hf
  rcases pair scan rows hj hj' hN small hf with h|h <;> omega

#print axioms price_bound
#print axioms geometry
#print axioms determinant
#print axioms pair
#print axioms agreement
end
end Winding.History.OpenPath.ResetPrice.Levels

namespace Winding.History.OpenPath.ResetPrice.Quadruple
open Shift First Slope

variable {x t N : ℕ}

theorem geometry (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 2200000005500016 ≤ N) (small : Agreement (2^64-1)) (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧ 4*u ≤ v+1 ∧
      oddCount x t = 431166034846567*u + 483615324366283*v ∧
      t = 683381996816440*u + 766512153894657*v :=
  Levels.geometry (j := 4) scan rows (by decide) (by decide) hN small hf

theorem determinant (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 2200000005500016 ≤ N) (small : Agreement (2^64-1)) (hf : Failure x t) :
    2365627332311699 * (t:ℤ) - 3749430612395068 * oddCount x t ≤ 1 := by
  have hh := Levels.determinant (j := 4) scan rows (by decide) (by decide) hN small hf
  norm_num at hh ⊢
  exact hh

theorem pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 2200000005500016 ≤ N) (small : Agreement (2^64-1)) (hf : Failure x t) :
    (oddCount x t = 1882012007945416 ∧ t = 2982918458500411) ∨
    (2365627332311699 ≤ oddCount x t ∧ 3749430612395068 ≤ t) :=
  Levels.pair (j := 4) scan rows (by decide) (by decide) hN small hf

theorem agreement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 2200000005500016 ≤ N) (small : Agreement (2^64-1))
    (hx : 1 < x) (ht : t < 2982918458500411) :
    CoefficientAt x t ↔ DropAt x t :=
  Levels.agreement (j := 4) scan rows (by decide) (by decide) hN small hx ht

/-- The same obstruction also certifies agreement when the odd count
alone is small. Every earlier count is bounded by the terminal one. -/
theorem agreement_by_count (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 2200000005500016 ≤ N) (small : Agreement (2^64-1))
    (hx : 1 < x) (hk : oddCount x t < 1882012007945416) :
    CoefficientAt x t ↔ DropAt x t := by
  apply first_iff hx
  intro i hi hf
  have hm := Bounded.odd_mono x hi
  rcases pair scan rows hN small hf with h|h <;> omega

#print axioms geometry
#print axioms determinant
#print axioms pair
#print axioms agreement
#print axioms agreement_by_count
end Winding.History.OpenPath.ResetPrice.Quadruple
