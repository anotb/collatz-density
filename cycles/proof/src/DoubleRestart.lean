import DoubleContact

/-!
A strict double drop moves the level by two and the clock by Q+2q.
Only the very first activation can need an offset above the old budget.
-/
namespace Winding.History.OpenPath.Reset.Two
open Slope SlopeOrigin Shift Real
noncomputable section

open Finset

abbrev q : ℤ := 483615324366283
abbrev period₂ : ℤ := 1398396683579133

def Active (n : ℕ) (J : ℕ → ℕ) (C : ℤ → ℤ → ℕ → Prop) (L a : ℤ) : Prop :=
  Aligned L a ∧ ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ twice ∧ C L a i

variable {n k v N w i : ℕ} {K L a : ℤ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop} {s Z R : ℝ}

theorem lift_entry (h : Started n J C L a) : Active n J C L a := by
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := h
  exact ⟨ha,t,ht,h₀,h₁.trans (by decide),hc⟩

theorem align_above (h : Aligned L a) : Aligned (L+1) (a+period) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v-1449894150711097,?_⟩
  norm_num [P,Q,period] at hv ⊢
  omega

theorem align_below (h : Aligned L a) : Aligned (L-1) (a-q) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v+766512153894657,?_⟩
  norm_num [P,Q,q] at hv ⊢
  omega

theorem align_two (h : Aligned L a) : Aligned (L-2) (a-period₂) := by
  have h' := align_below h.next
  rw [show L-1-1 = L-2 by omega, show a-period-q = a-period₂ by
    unfold period q period₂
    omega] at h'
  exact h'

/-- Choose the last contact whose odd count is within the transition bound.
If no drop occurred and enough dates remained, the next contact would still
be within the bound. -/
theorem Longer.stop₂ (h : Longer n J D C) (hs : Active n J C L a) :
    ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ twice+136 ∧ C L a i ∧
      (D i < L - 1 ∨ n < i+4096) := by
  classical
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := hs
  let U := (range (n+1)).filter (fun i =>
    0 ≤ a + J i ∧ a + J i ≤ twice+136 ∧ C L a i)
  have hU : U.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,by omega,hc⟩⟩
  let i := U.max' hU
  have hi : i ∈ U := U.max'_mem hU
  obtain ⟨hi',hlo,hhi,hit⟩ := mem_filter.mp hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi')
  refine ⟨i,hin,hlo,hhi,hit,?_⟩
  by_contra! hn
  have hn' := h.bound₂ _ _ _ hin hn.1 hit
  obtain ⟨j,hj,hj',hnext⟩ := h.fine₂ _ _ _ hn.2 ha hn.1 hlo hit
  have hmono := h.mono hj.le
  have hcount := h.count _ _ hj.le
  have hjU : j ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,hnext⟩
  exact hj.not_ge (U.le_max' j hjU)

theorem Longer.double (h : Longer n J D C) (hs : Active n J C L a)
    (hroom : 4216 ≤ a-period₂ + J n) : Started n J C (L-2) (a-period₂) := by
  obtain ⟨i,hi,_,hcount,_,hd⟩ := h.stop₂ hs
  have hsep : twice+136 < period₂ := by decide
  have := h.count _ _ hi
  exact h.wait_for (align_two hs.1) hroom hi (by omega) (by omega)

theorem Longer.pairs (h : Longer n J D C) (hs : Active n J C L a) (b : ℕ)
    (hroom : 4216 ≤ a - period₂*b + J n) :
    Active n J C (L-2*b) (a-period₂*b) := by
  induction b with
  | zero => simpa only [Nat.cast_zero,sub_zero,mul_zero] using hs
  | succ b ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub] at hroom
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,mul_add,mul_one,← sub_sub]
    have hp : 0 < period₂ := by decide
    exact lift_entry (h.double (ih (by omega)) hroom)

theorem Longer.shift (h : Longer n J D C) (hs : Started n J C L a) (b d : ℕ)
    (hroom : 4216 ≤ a - (period*d + period₂*b) + J n) :
    Active n J C (L-(d + 2*b:ℤ)) (a-(period*d+period₂*b)) := by
  have hb : 0 ≤ period₂*b := mul_nonneg (by decide) (by omega)
  rw [← sub_sub] at hroom
  rw [← sub_sub,← sub_sub]
  exact h.pairs (lift_entry (h.iterate hs d (by omega))) b hroom

#print axioms align_two
#print axioms Longer.stop₂
#print axioms Longer.pairs
#print axioms Longer.shift
end
end Winding.History.OpenPath.Reset.Two
