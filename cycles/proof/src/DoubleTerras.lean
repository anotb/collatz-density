import DoubleEnd

/-!
The two drops apply both to a period and to a finite prefix with both ends.
Below 2^64 we use the separate finite agreement hypothesis.
-/
namespace Winding.History.OpenPath.ResetPrice.Double
open Shift First FirstTilt Real SlopeOrigin Slope Reset Reset.Two
noncomputable section
variable {x t w n N u v k : ℕ}

theorem price_bound (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (h : Run x w n k v)
    (hk : k = 431166034846567*u + 483615324366283*v) :
    2*u ≤ v+1 := by
  have hf := fun i hi => h.big.trans (h.stays i hi)
  have hr := longer scan rows hN h.unit hf
  have hs : s w = (M:ℝ)*(log ((w:ℝ)-3/2)/ell - B w) := rfl
  have h₀ : D w 0 = B w := by simp [D]
  have hlim := (ResetPrice.conclude scan rows (by omega) h).1
  have hc := (Reset.gap hk hlim).1
  by_contra! hh
  obtain ⟨b,d,hslot⟩ := slots hk (by omega) (by omega)
  exact no_slots hr h₀ (fun _ => enter_empty h.unit hs) (fun _ => enter_above h.unit hs)
    h.total (nonnegative h) (preserved h) (ticks h.big) (old scan h) (fine h) hslot

theorem geometry (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧ 2*u ≤ v+1 ∧
      oddCount x t = 431166034846567*u + 483615324366283*v ∧
      t = 683381996816440*u + 766512153894657*v := by
  have hx : 2^64 ≤ x := by
    by_contra! hb
    exact small x (by omega) t hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf.2.1
  change Failure x (1+n) at hf
  obtain ⟨u,v,hu,hk,ht⟩ := cone scan rows (by omega) small hf
  have hr := from_start hx hf (reconstruct hk ht)
  exact ⟨u,v,hu,price_bound scan rows hN hr hk,hk,ht⟩

theorem determinant (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    1398396683579133 * (t:ℤ) - 2216406304605754 * oddCount x t ≤ 1 := by
  obtain ⟨u,v,_,hg,hk,ht⟩ := geometry scan rows hN small hf
  have he : 1398396683579133 * (t:ℤ) - 2216406304605754 * oddCount x t =
      2*(u:ℤ)-v := by
    rw [hk,ht]
    push_cast
    ring
  omega

theorem pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    (oddCount x t = 914781359212850 ∧ t = 1449894150711097) ∨
    (1398396683579133 ≤ oddCount x t ∧ 2216406304605754 ≤ t) := by
  obtain ⟨u,v,hu,hg,hk,ht⟩ := geometry scan rows hN small hf
  by_cases h : v = 1
  · left
    omega
  right
  omega

theorem agreement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (small : Agreement (2^64-1))
    (hx : 1 < x) (ht : t < 1449894150711097) :
    CoefficientAt x t ↔ DropAt x t := by
  apply first_iff hx
  intro i hi hf
  rcases pair scan rows hN small hf with h|h <;> omega

#print axioms price_bound
#print axioms geometry
#print axioms determinant
#print axioms pair
#print axioms agreement
end
end Winding.History.OpenPath.ResetPrice.Double
