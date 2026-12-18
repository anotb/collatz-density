import EightSource

/-!
The moving comparison on the suffix. The least-history and continuation
steps specialize MovingContact and BoundedContact to the second denominator.
-/
namespace Winding.Slope.Bounded.Eight
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

variable {x y z i d j r N : ℕ} {K : ℤ} {F T : Table}

def cut8 (x : ℕ) (K : ℤ) (i : ℕ) : ℤ :=
  scale*K + intercept + numer * oddCount x i - denom8*i

def Below8 (x : ℕ) (K : ℤ) (i y d : ℕ) : Prop :=
  Path 16 (shortcut^[i] x) y d ∧ score (hgt denom8) numer denom8 y d < cut8 x K i

def Contact8 (x : ℕ) (K : ℤ) (i : ℕ) : Prop := ∃ y d, Below8 x K i y d

private theorem lift8 (z : ℕ) : scale * hgt Q z ≤ hgt denom8 z := by
  rw [show denom8 = scale*Q by decide]
  unfold hgt height_shift
  apply Int.le_floor.mpr
  push_cast
  simp only [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by norm_num [scale])

/-- The two strict cuts can be compared before rounding. -/
theorem transfer (h : Below x K i z d) (hc : oddCount x i ≤ seam) : Below8 x K i z d := by
  refine ⟨h.1,?_⟩
  have hv : (oddCount x i:ℝ) - oddCount z d ≤ 2523918562778869 := by
    exact_mod_cast (show (oddCount x i:ℤ) - oddCount z d ≤ 2523918562778869 by
      unfold seam at hc
      omega)
  have hh := h.2
  unfold score at hh ⊢
  have ho : hgt denom z < cut x K i - slope*oddCount z d + denom*d := by omega
  suffices hgt denom8 z < cut8 x K i - numer*oddCount z d + denom8*d by omega
  unfold hgt height_shift at ho ⊢
  rw [Int.floor_lt] at ho ⊢
  norm_num [cut8,cut,numer,denom8,scale,intercept,slope,denom,budget,M,P,Q] at ho ⊢
  rw [mul_div_assoc] at ho ⊢
  linarith only [ho,hv]

theorem ceiling8 (hd : K-8 < D x i) (h : Below8 x K i z d) :
    (oddCount x i:ℤ) - oddCount z d + 16 < stop := by
  have hb := best_le (hgt Q) P (Q:ℤ) h.1
  have h₀ : K-7 ≤ score (hgt Q) P (Q:ℤ) z d + (Q:ℤ)*i - P * oddCount x i :=
    (show K-7 ≤ D x i by omega).trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by decide : 0 ≤ scale)
  have h₂ := h.2
  unfold score at h₁ h₂
  unfold cut8 at h₂
  have hl := lift8 z
  norm_num [numer,denom8,scale,intercept,stop,P,Q] at h₁ h₂ hl ⊢
  linarith only [h₁,h₂,hl]

private theorem least8 (hc : Contact8 x K i) :
    ∃ z d, Below8 x K i z d ∧ ∀ y s, Below8 x K i y s → size z d ≤ size y s := by
  classical
  have ex : ∃ k, ∃ z d, Below8 x K i z d ∧ size z d = k := by
    obtain ⟨z,d,h⟩ := hc
    exact ⟨_,z,d,h,rfl⟩
  obtain ⟨z,d,h,e⟩ := Nat.find_spec ex
  exact ⟨z,d,h,fun y s hy => e ▸ Nat.find_min' ex ⟨y,s,hy,rfl⟩⟩

def pt8 (x : ℕ) (K : ℤ) (i z d : ℕ) : ℤ :=
  cut8 x K i - numer * oddCount z d + denom8*d

private theorem pt8_above (h : Below8 x K i z d) : hgt denom8 z < pt8 x K i z d := by
  have hc := h.2
  unfold score at hc
  unfold pt8
  omega

private theorem pt8_before (h : Below8 x K i z d)
    (hm : ∀ y s, Below8 x K i y s → size z d ≤ size y s)
    (hj : j ≤ d) {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ j)
    (ht : size y s < size z j) (he : shortcut^[s] y = shortcut^[j] z) :
    pt8 x K i z d + numer * oddCount z j - denom8*j ≤
        score (hgt denom8) numer denom8 y s := by
  let r := d-j
  have hr : j+r = d := by unfold r; omega
  have hp : Path 16 (shortcut^[i] x) y (s+r) := by
    have hd := h.1.2.1
    refine ⟨hy,by omega,?_⟩
    rw [Nat.add_comm,Function.iterate_add_apply,he,← Function.iterate_add_apply,
        Nat.add_comm r j,hr,h.1.2.2]
  have hearly : size y (s+r) < size z d := by
    rw [← hr, size_add y, size_add z, he]
    omega
  by_contra! hn
  apply hearly.not_ge
  refine hm y (s+r) ⟨hp,?_⟩
  unfold pt8 at hn
  rw [← hr,oddCount_add,he.symm,Nat.cast_add,Nat.cast_add] at hn
  rw [score_add]
  linarith only [hn]

private theorem after8 (h : Below8 x K i z d)
    (hl : ∀ t > i, t ≤ i+120 → ¬ Contact8 x K t) (hj : d < j) (hwin : j ≤ 120)
    {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ 16) (he : shortcut^[s] y = shortcut^[j] z) :
    pt8 x K i z d + numer * oddCount z j - denom8*j ≤
        score (hgt denom8) numer denom8 y s := by
  let r := j-d
  have hr : d+r = j := by unfold r; omega
  have hp : Path 16 (shortcut^[i+r] x) y s := by
    refine ⟨hy,hs,?_⟩
    rw [he,← hr,Nat.add_comm d r,Function.iterate_add_apply,h.1.2.2,
      ← Function.iterate_add_apply,Nat.add_comm r i]
  by_contra! hn
  refine hl (i+r) (by omega) (by omega) ⟨y,s,hp,?_⟩
  unfold pt8 cut8 at hn
  rw [← hr,oddCount_add z,h.1.2.2,Nat.cast_add,Nat.cast_add] at hn
  unfold cut8
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hn]


private theorem row_at8 (hal : (Q:ℤ) ∣ K) (hc : Below8 x K i z d)
    (hl : first ≤ oddCount x i) (hd : K-8 < D x i)
    (hr : (r:ℤ) < denom8) (hm : ((r:ℤ)-pt8 x K i z d)%denom8=0) :
    ∃ t, first ≤ t ∧ t < stop ∧ row8 t = r := by
  let v := (oddCount x i:ℤ) - oddCount z d
  have hv : v+16 < (stop:ℤ) := ceiling8 hd hc
  have hl' : (first:ℤ) ≤ v+16 := by
    have := odd_le z d
    have := hc.1.2.1
    unfold v
    omega
  let t := (v+16).toNat
  have ht : (t:ℤ)-16 = v := by unfold t; omega
  refine ⟨t,by omega,by omega,?_⟩
  obtain ⟨e,he⟩ := hal
  have heq : pt8 x K i z d = (intercept + numer*v) + denom8 * (e-i+d) := by
    unfold pt8 cut8
    rw [he,show denom8 = scale * Q by decide]
    unfold v
    ring
  obtain ⟨c,hc'⟩ := Int.dvd_of_emod_eq_zero hm
  have h₂ : intercept + numer*v = (r:ℤ) + denom8 * (-(e-i+d)-c) := by
    rw [mul_sub denom8, mul_neg]
    linarith only [heq,hc']
  unfold row8
  rw [ht,h₂,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hr,
    Int.toNat_natCast]

theorem next8 (h : Data F T N) (hg : Rows8 F T) (hf : High x) (ht : Tall x)
    (hal : (Q:ℤ) ∣ K) (hi : Contact8 x K i)
    (hl : first ≤ oddCount x i) (hd : K-8 < D x i) :
    ∃ t > i, t ≤ i+120 ∧ Contact8 x K t := by
  by_contra! hn
  obtain ⟨z,d,hc,hmin⟩ := least8 hi
  have hz := hc.1.1
  have high := high_before h.floor hz hc.1.2.2 (high_forward hf i)
  have hw : Strong120 numer denom8 (pt8 x K i z d) z := by
    intro j hjb y s hy hD hj hs he
    rcases le_or_gt j d with j0|j1
    · exact pt8_before hc hmin j0 hy hj hs he
    · exact after8 hc hn j1 hjb hy hD he
  exact no_source8 h.floor h.front h.plane hg hz high (ht i z d hz hc.1.2.2)
    (pt8_above hc) hw (fun _ hr hm => row_at8 hal hc hl hd hr hm)

#print axioms transfer
#print axioms ceiling8
#print axioms next8
end
end Winding.Slope.Bounded.Eight
