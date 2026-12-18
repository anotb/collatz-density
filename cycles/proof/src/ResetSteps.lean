import ShortContact

/-!
# Iterating a signed moving threshold

The induction only needs an increasing shortcut clock, odd counts,
an integer price, and the two bounded continuation rules. Dates can
run through arbitrary intervals with no new odd input.
-/
namespace Winding.History.OpenPath.Reset
open Slope Finset

abbrev period : ℤ := 914781359212850
abbrev allowance : ℤ := 5500000

def line (L a : ℤ) : ℤ := M*L + budget - a

def Aligned (L a : ℤ) : Prop := (Q:ℤ) ∣ L - P*a

theorem Aligned.next {L a : ℤ} (ha : Aligned L a) :
    Aligned (L-1) (a-period) := by
  obtain ⟨v,hv⟩ := ha
  refine ⟨v+1449894150711097,?_⟩
  norm_num [Q,P,period] at hv ⊢
  omega

/-- The two scan rules are active only with at least 4096 steps left. -/
structure Rules (n : ℕ) (J : ℕ → ℕ) (D : ℕ → ℤ) (C : ℤ → ℤ → ℕ → Prop) : Prop where
  zero : J 0 = 0
  mono : Monotone J
  count : ∀ i j, i ≤ j → J j ≤ J i + (j-i)
  coarse : ∀ i, i+4096 ≤ n → ∃ j > i, j ≤ i+120 ∧ D j ≤ D i
  enter : ∀ (L a : ℤ) (i : ℕ), i ≤ n → D i ≤ L → 0 ≤ a + J i → a + J i ≤ allowance → C L a i
  bound : ∀ (L a : ℤ) (i : ℕ), i ≤ n → L ≤ D i → C L a i → a + J i < budget + 16
  fine : ∀ (L a : ℤ) (i : ℕ), i+4096 ≤ n → Aligned L a → L ≤ D i → 0 ≤ a + J i →
    C L a i → ∃ j > i, j ≤ i+120 ∧ C L a j

/-- A stage starts with a witnessed contact in the covered range. -/
def Started (n : ℕ) (J : ℕ → ℕ) (C : ℤ → ℤ → ℕ → Prop) (L a : ℤ) : Prop :=
  Aligned L a ∧ ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ budget ∧ C L a i

variable {n i r : ℕ} {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop}
  {L a : ℤ}

/-- Stop just after the offset becomes nonnegative. Each strict transition
adds at most 120 odd inputs, so the overshoot is at most 119. -/
theorem Rules.wait_for (h : Rules n J D C) (ha : Aligned L a)
    (hroom : 4216 ≤ a + J n) (hi : i ≤ n) (hl : D i ≤ L)
    (hneg : a + J i ≤ 0) : Started n J C L a := by
  classical
  let U := (range (n+1)).filter (fun t => D t ≤ L ∧ a + J t ≤ 0)
  have hU : U.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hneg⟩⟩
  let t := U.max' hU
  have ht : t ∈ U := U.max'_mem hU
  obtain ⟨ht',hd,ht₀⟩ := mem_filter.mp ht
  have htn : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht')
  by_cases hzero : 0 ≤ a + J t
  · exact ⟨ha,t,htn,hzero,ht₀.trans (by decide),h.enter L a t htn hd hzero (ht₀.trans (by decide))⟩
  have hguard : t+4096 ≤ n := by
    have := h.count _ _ htn
    omega
  obtain ⟨j,hj,hj',hprice⟩ := h.coarse t hguard
  have hjn : j ≤ n := by omega
  have h1 : D j ≤ L := hprice.trans hd
  have h2 : 0 ≤ a + J j := by
    by_contra! hh
    have hjU : j ∈ U := mem_filter.mpr ⟨mem_range.mpr (by omega),h1,hh.le⟩
    exact hj.not_ge (U.le_max' j hjU)
  have h3 : a + J j ≤ 119 := by
    have := h.count _ _ hj.le
    omega
  refine ⟨ha,j,hjn,h2,h3.trans (by decide),h.enter L a j hjn h1 h2 ?_⟩
  exact h3.trans (by decide)

/-- Choose the last contact whose odd count is within the transition bound.
If no drop occurred and enough dates remained, the next contact would still
be within the bound. -/
theorem Rules.stop (h : Rules n J D C) (hs : Started n J C L a) :
    ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ budget+136 ∧ C L a i ∧
      (D i < L ∨ n < i+4096) := by
  classical
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := hs
  let U := (range (n+1)).filter (fun i =>
    0 ≤ a + J i ∧ a + J i ≤ budget+136 ∧ C L a i)
  have hU : U.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,by omega,hc⟩⟩
  let i := U.max' hU
  have hi : i ∈ U := U.max'_mem hU
  obtain ⟨hi',hlo,hhi,hit⟩ := mem_filter.mp hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi')
  refine ⟨i,hin,hlo,hhi,hit,?_⟩
  by_contra! hn
  have hn' := h.bound _ _ _ hin hn.1 hit
  obtain ⟨j,hj,hj',hnext⟩ := h.fine _ _ _ hn.2 ha hn.1 hlo hit
  have hmono := h.mono hj.le
  have hcount := h.count _ _ hj.le
  have hjU : j ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,hnext⟩
  exact hj.not_ge (U.le_max' j hjU)

/-- With room for the next reset, the stopping point is a strict drop. -/
theorem Rules.advance (h : Rules n J D C) (hs : Started n J C L a)
    (hroom : 4216 ≤ a-period + J n) : Started n J C (L-1) (a-period) := by
  obtain ⟨i,hi,_,hcount,_,hd⟩ := h.stop hs
  have hsep : budget+136 < period := by decide
  have := h.count _ _ hi
  exact h.wait_for hs.1.next hroom hi (by omega) (by omega)

/-- Each successful stage lowers the level by one and displaces the offset
by one full period. Only the last target needs a separate room check. -/
theorem Rules.iterate (h : Rules n J D C) (hs : Started n J C L a) (r : ℕ)
    (hroom : 4216 ≤ a - period*r + J n) :
    Started n J C (L-r) (a-period*r) := by
  induction r with
  | zero => simpa only [Nat.cast_zero,sub_zero,mul_zero] using hs
  | succ r ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub] at hroom
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,← sub_sub]
    have hp : 0 < period := by decide
    exact h.advance (ih (by omega)) hroom

#print axioms Aligned.next
#print axioms Rules.wait_for
#print axioms Rules.stop
#print axioms Rules.advance
#print axioms Rules.iterate
end Winding.History.OpenPath.Reset
