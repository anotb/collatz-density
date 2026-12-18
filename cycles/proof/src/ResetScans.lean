import ResetSteps

/-! Concrete rules from the two finite scans. -/
namespace Winding.History.OpenPath.Reset
open Slope SlopeOrigin Shift Real
noncomputable section

variable {x w n N i y d : ℕ} {L a : ℤ} {s : ℝ}

def OnLine (w : ℕ) (L a : ℤ) (i : ℕ) : Prop :=
  Short.Contact w (line L a) i

private theorem high_part (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w) (hi : i+4096 ≤ n) :
    ∀ j ≤ 4096, 2^60 ≤ shortcut^[j] (shortcut^[i] w) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact (show 2^60 ≤ (2:ℕ)^64 by decide).trans (hf _ (by omega))

theorem coarse_step (scan : FiniteWindow.FastMixed)
    (hw : w%3 ≠ 0) (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w) (hi : i+4096 ≤ n) :
    ∃ j > i, j ≤ i+120 ∧ D w j ≤ D w i := by
  obtain ⟨j,hj,hj',hprice⟩ := FiniteWindow.certified4096 scan
    (unit_forward hw i) (high_part hf hi)
  refine ⟨i+j,by omega,by omega,?_⟩
  unfold D
  rw [oddCount_add,Nat.add_comm i j,Function.iterate_add_apply,Nat.cast_add,Nat.cast_add]
  linarith only [hprice]

theorem round_upper (z : ℕ) :
    hgt denom z < M * (hgt Q z + 1) := by
  unfold hgt height_shift
  apply Int.floor_lt.mpr
  rw [denom,Int.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_one,mul_assoc,mul_div_assoc]
  exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) (by norm_num [M])

/-- A minimizing old path enters the tilted line even at equality with allowance. -/
theorem enter_price (hw : w%3 ≠ 0) (hl : D w i ≤ L)
    (he : a + oddCount w i ≤ allowance) : OnLine w L a i := by
  obtain ⟨y,d,ho,hb⟩ := best_spec (hgt Q) P Q 16 (unit_forward hw i)
  change B _ = _ at hb
  refine ⟨y,d,ho.1,?_⟩
  unfold D at hl
  rw [hb] at hl
  have hm := mul_le_mul_of_nonneg_left hl (by decide : 0 ≤ M)
  unfold score at hm ⊢
  unfold line Slope.slope denom
  have hcnt : (0:ℤ) ≤ oddCount y d := by omega
  have hg : budget = M+allowance := by decide
  linarith only [hm,round_upper y,hg,hcnt,he]

theorem enter_empty (hw : w%3 ≠ 0)
    (hs : s = (M:ℝ) * (log ((w:ℝ)-3/2)/ell - B w))
    (ha : s < (budget:ℝ) - a) : OnLine w (B w) a 0 := by
  refine ⟨w,0,⟨hw,by decide,rfl⟩,?_⟩
  simp only [score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  apply Int.floor_lt.mpr
  have hr : (denom:ℝ) * log ((w:ℝ)-3/2) / log 2 = M * (log ((w:ℝ)-3/2) / ell) := by
    rw [ell,denom,Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
    ring
  rw [hr,line,Int.cast_sub,Int.cast_add,Int.cast_mul]
  rw [hs,mul_sub] at ha
  refine (sub_lt_iff_lt_add.mp ha).trans_eq ?_
  ring

theorem net (hl : L ≤ D w i) (hc : Short.Below w (line L a) i y d) :
    a + oddCount w i - oddCount y d < budget := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have hd : L ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount w i :=
    hl.trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold line Slope.slope denom at h₂
  linarith only [h₁,h₂,floor_lift y]

/-- Only the translated offset at the current date is converted to a natural. -/
theorem fine_step (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w)
    (hi : i+4096 ≤ n) (ha : Aligned L a) (hl : L ≤ D w i)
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
  have he (y d : ℕ) : Short.Below u S 0 y d ↔ Short.Below w (line L a) i y d := by
    simp only [Short.Below,Function.iterate_zero_apply,oddCount_zero,Nat.cast_zero,
      mul_zero,add_zero,sub_zero,u,S]
  have first : Short.Contact u S 0 := by
    obtain ⟨y,d,h⟩ := hc
    exact ⟨y,d,(he y d).mpr h⟩
  have hpart : ∀ j ≤ 0+4096, 2^60 ≤ shortcut^[j] u := high_part hf hi
  obtain ⟨j,hj,hj',y,d,hpath,hprice⟩ :=
    Short.certified (D := 4096) (by decide) rows hpart hal first (by
      intro y d h
      have hr := net hl ((he y d).mp h)
      unfold budget at hr
      rw [oddCount_zero]
      omega)
  refine ⟨i+j,by omega,by omega,y,d,?_,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact hpath
  unfold S u at hprice
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hprice]

theorem scan_rules (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w) :
    Rules n (oddCount w) (D w) (OnLine w) := by
  refine ⟨oddCount_zero w,?_,?_,fun _ => coarse_step scan hw hf,
    fun _ _ _ _ hl _ he => enter_price hw hl he,?_,
    fun _ _ _ => fine_step rows hN hf⟩
  · intro i j hij
    have ht := oddCount_add w i (j-i)
    rw [Nat.add_sub_of_le hij] at ht
    omega
  · intro i j hij
    have ht := oddCount_add w i (j-i)
    rw [Nat.add_sub_of_le hij] at ht
    exact ht.trans_le (Nat.add_le_add_left (odd_bound _ _) _)
  intro L a i _ hl hc
  obtain ⟨y,d,hc⟩ := hc
  have h₁ := net hl hc
  have h₂ := (odd_bound y d).trans hc.1.2.1
  omega

#print axioms coarse_step
#print axioms round_upper
#print axioms enter_price
#print axioms enter_empty
#print axioms net
#print axioms fine_step
#print axioms scan_rules
end
end Winding.History.OpenPath.Reset
