import TiltHistory

/-!
# Removing the first candidate at every starting height

A net gain of one coarse step would allow us to continue a tilted
contact to within 4096 of the endpoint. The charge at that date
would be at most half a step plus the short incoming error.
-/
namespace Winding.History.OpenPath.FirstTilt
open Shift First Real SlopeOrigin
noncomputable section

variable {x w i n y d : ℕ}

open Slope
variable {t N : ℕ}

theorem impossible (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (h : Stretch x w n)
    (hj : 300000000004096 ≤ oddCount w n) : False := by
  obtain ⟨a,_,i,hi,hn,y,d,hc⟩ := terminal_contact scan rows hN h
  have hsum := oddCount_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at hsum
  have hl := late_price h hi hc (by
    have := odd_bound (shortcut^[i] w) (n-i)
    omega)
  have ht := cost_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at ht
  have hx := h.big
  have hu := end_charge (w:=shortcut^[i] w) (i:=n-i) (by omega : 0<x) (fun j h' => by
    rw [← Function.iterate_add_apply]
    exact h.stays _ (by omega))
  have hp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  have he : 1650/(x:ℝ) + ((n-i:ℕ):ℝ)/(3*x) + 1/(3*x) ≤ chargeBound x := by
    rw [show (1650:ℝ)/x = 4950/(3*x) by field_simp; ring,←add_div,←add_div]
    unfold chargeBound
    have hle : ((n-i:ℕ):ℝ) ≤ 4096 := by exact_mod_cast (show n-i ≤ 4096 by omega)
    exact div_le_div_of_nonneg_right (by linarith only [hle]) (by positivity)
  linarith only [h.rise,hl,ht,hu,he,small_charge hx,ell_pos]

/-- No finite segment can gain a full step across the coarse grid. -/
theorem no_step (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (hx : 2^64 ≤ x) (hf : Failure x t) :
    (Q : ℤ)*t ≤ P*oddCount x t := by
  have hj := (first_bound (above_short scan (by omega) hf)).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf.2.1
  by_contra! hh
  change P * oddCount x (1+n) < (Q:ℤ)*((1+n : ℕ):ℤ) at hh
  rw [Nat.cast_add,Nat.cast_one] at hh
  have hs := strip hx hf (by have h' := sub_pos.mpr hh; omega)
  apply impossible scan rows hN hs
  change 378716745326851 ≤ oddCount x (1+n) at hj
  rw [oddCount_add,Function.iterate_one] at hj
  have := odd_bound x 1
  omega

/-- Every surviving pair lies in a positive integer cone. -/
theorem cone (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧
        oddCount x t = 431166034846567*u + 483615324366283*v ∧
        t = 683381996816440*u + 766512153894657*v := by
  have hx : 2^64 ≤ x := by
    by_contra! hb
    exact small x (by omega) t hf
  have hd := no_step scan rows hN hx hf
  have he := FirstRate.positive_coordinate hf.2.2.1 hf.2.1
  have ⟨hk,ht⟩ := FirstRate.coordinates t (oddCount x t)
  let u : ℤ := 483615324366283 * t - 766512153894657 * oddCount x t
  let v : ℤ := 683381996816440 * oddCount x t - 431166034846567 * t
  have hu : 0 < u := he
  have hv : 0 ≤ v := sub_nonneg.mpr hd
  refine ⟨u.toNat,v.toNat,by omega,?_,?_⟩
  · have h₁ : (oddCount x t:ℤ) = 431166034846567 * (u.toNat:ℤ) +
        483615324366283 * (v.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv]
      unfold u v
      rw [← neg_sub ((431166034846567:ℤ)*t),mul_neg,← sub_eq_add_neg]
      exact hk
    exact_mod_cast h₁
  · have h₂ : (t:ℤ) = 683381996816440 * (u.toNat:ℤ) + 766512153894657 * (v.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv]
      unfold u v
      rw [← neg_sub ((431166034846567:ℤ)*t),mul_neg,← sub_eq_add_neg]
      exact ht
    exact_mod_cast h₂

theorem pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    (oddCount x t = 431166034846567 ∧ t = 683381996816440) ∨
    (862332069693134 ≤ oddCount x t ∧ 1366763993632880 ≤ t) := by
  obtain ⟨u,v,hu,hk,ht⟩ := cone scan rows hN small hf
  by_cases h : v = 0
  · by_cases h' : u = 1
    · left
      omega
    right
    omega
  right
  omega

theorem agreement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (small : Agreement (2^64-1)) (hx : 1 < x) (ht : t < 683381996816440) :
    CoefficientAt x t ↔ DropAt x t := by
  apply first_iff hx
  intro i hi hf
  rcases pair scan rows hN small hf with h|h <;> omega


#print axioms impossible
#print axioms no_step
#print axioms cone
#print axioms pair
#print axioms agreement
end
end Winding.History.OpenPath.FirstTilt
