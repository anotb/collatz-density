import ThirdTerras

/-!
# Variable-size finite resets

A drop by d units uses d M + 5500016 rows. The reset moves the original
clock by Q+dq. The inequality between these quantities holds for d ≤ 6.
The number r below is the largest available drop less two.
-/
namespace Winding.History.OpenPath.Reset.Level
open Slope SlopeOrigin Shift Real Two Finset
noncomputable section

abbrev width (d : ℤ) : ℤ := 550000000000000*d + 5500000
abbrev span (d : ℤ) : ℤ := 431166034846567 + 483615324366283*d

structure Family (r : ℤ) (n : ℕ) (J : ℕ → ℕ) (D : ℕ → ℤ)
    (C : ℤ → ℤ → ℕ → Prop) : Prop extends Rules n J D C where
  low : 1 ≤ r
  high : r ≤ 4
  ceiling : ∀ d, 1 ≤ d → d ≤ r + 2 → ∀ (L a : ℤ) (i : ℕ), i ≤ n → L-d < D i →
    C L a i → a + J i < width d + 16
  next : ∀ d, 1 ≤ d → d ≤ r + 2 → ∀ (L a : ℤ) (i : ℕ), i+4096 ≤ n → Aligned L a →
    L-d < D i → 0 ≤ a + J i → C L a i → ∃ j > i, j ≤ i+120 ∧ C L a j

variable {w n N i y e : ℕ} {r d L a : ℤ} {s : ℝ}

/-- An empty history at any signed translate of the initial line. -/
theorem enter (hw : w%3 ≠ 0)
    (hs : s = (M:ℝ) * (log ((w:ℝ)-3/2)/ell - B w))
    (ha : s < (M:ℝ)*d + budget - a) : OnLine w (B w + d) a 0 := by
  refine ⟨w,0,⟨hw,by decide,rfl⟩,?_⟩
  simp only [score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  apply Int.floor_lt.mpr
  have hr : (denom:ℝ) * log ((w:ℝ)-3/2) / log 2 = M * (log ((w:ℝ)-3/2) / ell) := by
    rw [ell,denom,Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
    ring
  rw [hr,line,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_add]
  rw [hs,mul_sub] at ha
  refine (sub_lt_iff_lt_add.mp ha).trans_eq ?_
  ring

theorem net_bound (hl : L-d < D w i) (hc : Short.Below w (line L a) i y e) :
    a + oddCount w i - oddCount y e < width d := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have hd : L-d+1 ≤ score (hgt Q) P (Q:ℤ) y e + (Q:ℤ)*i - P * oddCount w i :=
    (show L-d+1 ≤ D w i by omega).trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold line Slope.slope denom at h₂
  have hw : width d = (d-1)*M + budget := by unfold width M budget; ring
  linarith only [h₁,h₂,floor_lift y,hw]

theorem next_contact (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : width d + 16 ≤ N) (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w)
    (hi : i+4096 ≤ n) (ha : Aligned L a) (hl : L-d < D w i)
    (hslot : 0 ≤ a + oddCount w i) (hc : OnLine w L a i) :
    ∃ j > i, j ≤ i+120 ∧ OnLine w L a j := by
  let u := shortcut^[i] w
  let b := (a + oddCount w i).toNat
  let S := line L a + Slope.slope * oddCount w i - denom * i
  have hb : (b:ℤ) = a + oddCount w i := Int.toNat_of_nonneg hslot
  have hal : (S - (budget + Slope.slope*b)) % denom = 0 := by
    obtain ⟨r,hr⟩ := ha
    rw [hb]
    refine Int.emod_eq_zero_of_dvd ⟨r-i,?_⟩
    unfold S line Slope.slope denom
    linarith only [congrArg (M * ·) hr]
  have he (y e : ℕ) : Short.Below u S 0 y e ↔ Short.Below w (line L a) i y e := by
    simp only [Short.Below,Function.iterate_zero_apply,oddCount_zero,Nat.cast_zero,
      mul_zero,add_zero,sub_zero,u,S]
  have first : Short.Contact u S 0 := by
    obtain ⟨y,e,h⟩ := hc
    exact ⟨y,e,(he y e).mpr h⟩
  have hpart : ∀ j ≤ 0+4096, 2^60 ≤ shortcut^[j] u := by
    intro j hj
    unfold u
    rw [← Function.iterate_add_apply]
    exact (show 2^60 ≤ (2:ℕ)^64 by decide).trans (hf _ (by omega))
  obtain ⟨j,hj,hj',y,e,hpath,hprice⟩ :=
    Short.certified (D := 4096) (by decide) rows hpart hal first (by
      intro y e h
      have hr := net_bound hl ((he y e).mp h)
      rw [oddCount_zero]
      omega)
  refine ⟨i+j,by omega,by omega,y,e,?_,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact hpath
  unfold S u at hprice
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hprice]

theorem family (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hN : width (r+2) + 16 ≤ N) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w) :
    Family r n (oddCount w) (D w) (OnLine w) := by
  unfold width at hN
  refine ⟨scan_rules scan rows (by omega) hw hf,hr,hr',?_,?_⟩
  · intro d _ _ L a i _ hl hc
    obtain ⟨y,e,hc⟩ := hc
    have h₁ := net_bound hl hc
    have h₂ := (odd_bound y e).trans hc.1.2.1
    omega
  intro d _ hd L a i
  exact next_contact rows (d := d) (by unfold width; omega) hf

def Entry (d : ℤ) (n : ℕ) (J : ℕ → ℕ) (C : ℤ → ℤ → ℕ → Prop) (L a : ℤ) : Prop :=
  Aligned L a ∧ ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ width d ∧ C L a i

variable {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop}

theorem active_entry (hs : Active n J C L a) (hd : 2 ≤ d) : Entry d n J C L a := by
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := hs
  exact ⟨ha,t,ht,h₀,h₁.trans (by unfold twice width; omega),hc⟩

theorem align_up (h : Aligned L a) (d : ℤ) : Aligned (L+d) (a+span d) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v - (683381996816440 + 766512153894657*d),?_⟩
  norm_num [P,Q,span] at hv ⊢
  omega

theorem align_down (h : Aligned L a) (d : ℤ) : Aligned (L-d) (a-span d) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v + (683381996816440 + 766512153894657*d),?_⟩
  norm_num [P,Q,span] at hv ⊢
  omega

/-- The last contact in the enlarged range must drop by d or be late. -/
theorem Family.stop_at (h : Family r n J D C) (hd : 1 ≤ d) (hd' : d ≤ r+2)
    (hs : Entry d n J C L a) :
    ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ width d + 136 ∧ C L a i ∧
      (D i ≤ L-d ∨ n < i+4096) := by
  classical
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := hs
  let U := (range (n+1)).filter (fun i =>
    0 ≤ a + J i ∧ a + J i ≤ width d + 136 ∧ C L a i)
  have hU : U.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,by omega,hc⟩⟩
  let i := U.max' hU
  have hi : i ∈ U := U.max'_mem hU
  obtain ⟨hi',hlo,hhi,hit⟩ := mem_filter.mp hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi')
  refine ⟨i,hin,hlo,hhi,hit,?_⟩
  by_contra! hn
  have hn' := h.ceiling d hd hd' _ _ _ hin hn.1 hit
  obtain ⟨j,hj,hj',hnext⟩ := h.next d hd hd' _ _ _ hn.2 ha hn.1 hlo hit
  have hmono := h.mono hj.le
  have hcount := h.count _ _ hj.le
  have hjU : j ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,hnext⟩
  exact hj.not_ge (U.le_max' j hjU)

theorem Family.restart (h : Family r n J D C) (hd : 1 ≤ d) (hd' : d ≤ r+2)
    (hs : Entry d n J C L a) (hroom : 4216 ≤ a-span d + J n) :
    Active n J C (L-d) (a-span d) := by
  obtain ⟨i,hi,_,hcount,_,hend⟩ := h.stop_at hd hd' hs
  have hsep : width d + 136 < span d := by
    have := h.high
    unfold width span
    omega
  have := h.count _ _ hi
  exact lift_entry (h.wait_for (align_down hs.1 d) hroom hi (by omega) (by omega))

theorem Family.many (h : Family r n J D C) (hd : 2 ≤ d) (hd' : d ≤ r+2)
    (hs : Active n J C L a) (b : ℕ) (hroom : 4216 ≤ a-span d*b + J n) :
    Active n J C (L-d*b) (a-span d*b) := by
  induction b with
  | zero => simpa only [Nat.cast_zero,sub_zero,mul_zero] using hs
  | succ b ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub] at hroom
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,mul_add,mul_one,← sub_sub]
    have hp : 0 < span d := by unfold span; omega
    exact h.restart (by omega) hd' (active_entry (ih (by omega)) hd) hroom

/-- Use b large drops and m small ones. The room test is only needed
at the last target since all clock displacements are positive. -/
theorem Family.shift (h : Family r n J D C) (hs : Active n J C L a) (b m : ℕ)
    (hroom : 4216 ≤ a - (span (r+1)*m + span (r+2)*b) + J n) :
    Active n J C (L-((r+1)*m + (r+2)*b:ℤ)) (a-(span (r+1)*m + span (r+2)*b)) := by
  have hr := h.low
  have hb : 0 ≤ span (r+2)*b := mul_nonneg (by unfold span; omega) (by omega)
  rw [← sub_sub] at hroom
  rw [← sub_sub,← sub_sub]
  exact h.many (by omega) le_rfl (h.many (d := r+1) (by omega) (by omega) hs m
    (by omega)) b hroom

#print axioms enter
#print axioms net_bound
#print axioms next_contact
#print axioms family
#print axioms active_entry
#print axioms align_up
#print axioms align_down
#print axioms Family.stop_at
#print axioms Family.restart
#print axioms Family.many
#print axioms Family.shift
end
end Winding.History.OpenPath.Reset.Level
