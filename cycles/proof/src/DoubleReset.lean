import DoubleRestart

/-!
Write k = Qu+qv. If 2u ≥ v+2 and u ≤ v+1, then v single levels
can be paid by d singles and b doubles with total displacement k−Q.
The same construction gives a comparison one level higher.
-/
namespace Winding.History.OpenPath.Reset.Two
open Slope SlopeOrigin Shift Real
noncomputable section

variable {n k v N w i : ℕ} {K L a : ℤ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop} {s Z R : ℝ}


abbrev offset (a : ℤ) (k : ℕ) := a - ((k:ℤ) - Q)

def Slots (k v b d : ℕ) : Prop :=
  (v:ℤ) = d + 2*(b:ℤ) ∧ (k:ℤ) - Q = period*d + period₂*b

theorem slots {u : ℕ} (hk : k = 431166034846567*u + 483615324366283*v)
    (h : u ≤ v+1) (h' : v+2 ≤ 2*u) : ∃ b d : ℕ, Slots k v b d := by
  refine ⟨v+1-u, 2*u-v-2,?_⟩
  unfold Slots period period₂ Q
  omega

theorem end_room (hk : J n + 1 = k) (ha : Choice K s a) :
    4216 ≤ offset a k + J n := by
  have := ha.low
  unfold offset
  unfold allowance at this
  omega

variable {b d : ℕ}

theorem Longer.baseline (h : Longer n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (hs : Slots k v b d) (ha : Choice K s a) (hk : J n + 1 = k) :
    Active n J C (K-v) (offset a k) := by
  have hr := end_room hk ha
  unfold offset at hr ⊢
  rw [hs.2] at hr
  have hp : 0 ≤ period*d + period₂*b :=
    add_nonneg (mul_nonneg (by decide) (by omega)) (mul_nonneg (by decide) (by omega))
  rw [hs.1,hs.2]
  exact h.shift (h.first hz he ha (by omega)) b d hr

/-- The shift above the baseline costs one single reset less.
If all resets were double, start one level higher instead. -/
theorem Longer.above (h : Longer n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (hs : Slots k v b d) (ha : Choice K s a) (hk : J n + 1 = k)
    (hp : Active n J C (K+1) (a+period)) :
    Active n J C (K-v+1) (offset a k+period) := by
  have hr := end_room hk ha
  unfold offset at hr ⊢
  rw [hs.2] at hr ⊢
  rw [hs.1]
  have hpos : 0 < period := by decide
  rcases d with _|d
  · simp only [Nat.cast_zero,mul_zero,zero_add] at hr ⊢
    rw [show K-2*(b:ℤ)+1 = K+1-2*(b:ℤ) by omega,
        show a-period₂*b+period = a+period-period₂*b by omega]
    exact h.pairs hp b (by omega)
  · have hi : 4216 ≤ a + J n := by
      have hh : 0 ≤ period*(d+1:ℕ) + period₂*b :=
        add_nonneg (mul_nonneg (by decide) (by omega)) (mul_nonneg (by decide) (by omega))
      omega
    have h₀ := h.first hz he ha hi
    rw [Nat.cast_succ,mul_add,mul_one] at hr ⊢
    rw [show K-((d:ℤ)+1+2*b)+1=K-(d+2*b:ℤ) by omega,
        show a-(period*d+period+period₂*b)+period=a-(period*d+period₂*b) by omega]
    exact h.shift h₀ b d (by omega)

#print axioms slots
#print axioms end_room
#print axioms Longer.baseline
#print axioms Longer.above
end
end Winding.History.OpenPath.Reset.Two
