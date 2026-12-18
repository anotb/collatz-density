import ResetImplication

/-!
A second portion of the same moving grid allows the current integer
level to be one below the level that started the comparison. A later
contact is obtained from the original finite scan interface.
-/
namespace Winding.History.OpenPath.Reset.Two
open Slope SlopeOrigin Shift Real
noncomputable section

abbrev twice : ℤ := 1100000005500000

structure Longer (n : ℕ) (J : ℕ → ℕ) (D : ℕ → ℤ)
    (C : ℤ → ℤ → ℕ → Prop) : Prop extends Rules n J D C where
  bound₂ : ∀ (L a : ℤ) (i : ℕ), i ≤ n → L - 1 ≤ D i → C L a i → a + J i < twice + 16
  fine₂ : ∀ (L a : ℤ) (i : ℕ), i+4096 ≤ n → Aligned L a → L - 1 ≤ D i → 0 ≤ a + J i →
    C L a i → ∃ j > i, j ≤ i+120 ∧ C L a j

variable {w n N i y d : ℕ} {L a : ℤ} {s : ℝ}

private theorem high_part (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w) (hi : i+4096 ≤ n) :
    ∀ j ≤ 4096, 2^60 ≤ shortcut^[j] (shortcut^[i] w) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact (show 2^60 ≤ (2:ℕ)^64 by decide).trans (hf _ (by omega))

theorem enter_above (hw : w%3 ≠ 0)
    (hs : s = (M:ℝ) * (log ((w:ℝ)-3/2)/ell - B w))
    (ha : s < (M:ℝ) + budget - a) : OnLine w (B w + 1) a 0 := by
  refine ⟨w,0,⟨hw,by decide,rfl⟩,?_⟩
  simp only [score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  apply Int.floor_lt.mpr
  have hr : (denom:ℝ) * log ((w:ℝ)-3/2) / log 2 = M * (log ((w:ℝ)-3/2) / ell) := by
    rw [ell,denom,Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
    ring
  rw [hr,line,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_one]
  rw [hs,mul_sub] at ha
  refine (sub_lt_iff_lt_add.mp ha).trans_eq ?_
  ring

theorem net₂ (hl : L - 1 ≤ D w i) (hc : Short.Below w (line L a) i y d) :
    a + oddCount w i - oddCount y d < twice := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have hd : L - 1 ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount w i :=
    hl.trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold line Slope.slope denom at h₂
  have hf : twice = M + budget := by decide
  linarith only [h₁,h₂,floor_lift y,hf]

/-- Only the translated offset at the current date is converted to a natural. -/
theorem fine_step₂ (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w)
    (hi : i+4096 ≤ n) (ha : Aligned L a) (hl : L - 1 ≤ D w i)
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
      have hr := net₂ hl ((he y d).mp h)
      unfold twice at hr
      rw [oddCount_zero]
      omega)
  refine ⟨i+j,by omega,by omega,y,d,?_,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact hpath
  unfold S u at hprice
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hprice]

theorem longer (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1100000005500016 ≤ N) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w) :
    Longer n (oddCount w) (D w) (OnLine w) := by
  refine ⟨scan_rules scan rows (by omega) hw hf,?_,fun _ _ _ => fine_step₂ rows hN hf⟩
  intro L a i _ hl hc
  obtain ⟨y,d,hc⟩ := hc
  have h₁ := net₂ hl hc
  have h₂ := (odd_bound y d).trans hc.1.2.1
  omega

#print axioms enter_above
#print axioms net₂
#print axioms fine_step₂
#print axioms longer
end
end Winding.History.OpenPath.Reset.Two
