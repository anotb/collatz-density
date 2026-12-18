import ResetEnd
import ResetLine

/-!
# Two independent bounds on the counts before the first descent

In the coordinates (u,v) from the adjacent approximations, v ≥ 0
comes from the first shifted sweep. Restarting at successive levels
additionally gives u ≤ v + 1. At equality it also locates the initial
and final states near a common boundary.
-/
namespace Winding.History.OpenPath.ResetPrice
open Shift First FirstTilt Real SlopeOrigin Slope
noncomputable section

variable {x w i n y d k v N : ℕ}

variable {t u : ℕ}

theorem conclude (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (h : Run x w n k v) :
    k < v*914781359212850 + 2*Q ∧
    (k = v*914781359212850 + Q →
      ∃ l : ℤ, Reset.Allowed (B w) l ∧ (l:ℝ) ≤ s w ∧ Z x w n < (l:ℝ) + margin x) :=
  Reset.resolve scan rows hN h.unit (fun j hj => h.big.trans (h.stays j hj)) h.total
    rfl (nonnegative h) (preserved h) (ticks h.big) (old scan h) (fine h)

theorem reconstruct (hk : k = 431166034846567*u + 483615324366283*v)
    (ht : t = 683381996816440*u + 766512153894657*v) :
    (v:ℤ) = P * k - (Q:ℤ)*t := by
  rw [hk,ht]
  norm_num [P,Q]
  ring

theorem geometry (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ v+1 ∧
        oddCount x t = 431166034846567*u + 483615324366283*v ∧
        t = 683381996816440*u + 766512153894657*v ∧
        (u = v+1 → ∃ l : ℤ, Reset.Allowed (B (shortcut x)) l ∧
          (l:ℝ) ≤ s (shortcut x) ∧ Z x (shortcut x) (t-1) < (l:ℝ) + margin x) := by
  have hx : 2^64 ≤ x := by
    by_contra! hb
    exact small x (by omega) t hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf.2.1
  change Failure x (1+n) at hf
  obtain ⟨u,v,hu,hk,ht⟩ := cone scan rows hN small hf
  have hr := from_start hx hf (reconstruct hk ht)
  obtain ⟨hb,hc⟩ := conclude scan rows hN hr
  have hg := Reset.gap hk hb
  refine ⟨u,v,hu,by omega,hk,ht,?_⟩
  intro he
  rw [show 1+n-1=n by omega]
  exact hc (hg.2.mp (by omega))

theorem determinants (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    431166034846567*(t:ℤ) - 683381996816440*oddCount x t ≤ 0 ∧
    914781359212850*(t:ℤ) - 1449894150711097*oddCount x t ≤ 1 := by
  obtain ⟨u,v,_,hg,hk,ht,_⟩ := geometry scan rows hN small hf
  have he : 914781359212850*(t:ℤ) - 1449894150711097*oddCount x t = (u:ℤ)-v := by
    rw [hk,ht]
    push_cast
    ring
  rw [he]
  have hv := reconstruct hk ht
  norm_num [P,Q] at hv
  omega

theorem next_pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    (oddCount x t = 431166034846567 ∧ t = 683381996816440) ∨
    (oddCount x t = 914781359212850 ∧ t = 1449894150711097) ∨
    (1345947394059417 ≤ oddCount x t ∧ 2133276147527537 ≤ t) := by
  obtain ⟨u,v,hu,hg,hk,ht,_⟩ := geometry scan rows hN small hf
  by_cases h₀ : v = 0
  · left; omega
  by_cases h₁ : v = 1 ∧ u = 1
  · right; left; omega
  right; right
  by_cases h : 2 ≤ v <;> omega

#print axioms conclude
#print axioms reconstruct
#print axioms geometry
#print axioms determinants
#print axioms next_pair
end
end Winding.History.OpenPath.ResetPrice
