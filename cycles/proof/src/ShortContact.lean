import ShortSource
import LocalPlane

/-!
# Finite continuation of a contact below a signed moving threshold

The only trajectory bounds are on the observed dates i through i+D.
No height control is required before that window or beyond it.
-/
namespace Winding.Slope.Short
open History History.OpenPath Shift
open Bounded (Strong120)

variable {x y z i j d r D N a : ℕ} {S : ℤ} {F T : Table}

theorem least_contact (hc : Contact x S i) :
    ∃ z d, Below x S i z d ∧ ∀ y s, Below x S i y s → size z d ≤ size y s := by
  classical
  have ex : ∃ k, ∃ z d, Below x S i z d ∧ size z d = k := by
    obtain ⟨z,d,h⟩ := hc
    exact ⟨_,z,d,h,rfl⟩
  obtain ⟨z,d,h,e⟩ := Nat.find_spec ex
  exact ⟨z,d,h,fun y s hy => e ▸ Nat.find_min' ex ⟨y,s,hy,rfl⟩⟩

def boundary (x : ℕ) (S : ℤ) (i z d : ℕ) : ℤ :=
  S + slope * oddCount x i - denom * i - slope * oddCount z d + denom*d

theorem boundary_above (h : Below x S i z d) : hgt denom z < boundary x S i z d := by
  have hc := h.2
  unfold score at hc
  unfold boundary
  omega

theorem boundary_before (h : Below x S i z d)
    (hm : ∀ y s, Below x S i y s → size z d ≤ size y s)
    (hj : j ≤ d) {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ j)
    (ht : size y s < size z j) (he : shortcut^[s] y = shortcut^[j] z) :
    boundary x S i z d + slope * oddCount z j - denom*j ≤
        score (hgt denom) slope denom y s := by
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
  unfold boundary at hn
  rw [← hr,oddCount_add,he.symm,Nat.cast_add,Nat.cast_add] at hn
  rw [score_add]
  linarith only [hn]

private theorem after120 (h : Below x S i z d)
    (hl : ∀ t > i, t ≤ i+120 → ¬ Contact x S t) (hj : d < j) (hwin : j ≤ 120)
    {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ 16) (he : shortcut^[s] y = shortcut^[j] z) :
    boundary x S i z d + slope * oddCount z j - denom*j ≤
        score (hgt denom) slope denom y s := by
  let r := j-d
  have hr : d+r = j := by unfold r; omega
  have hp : Path 16 (shortcut^[i+r] x) y s := by
    refine ⟨hy,hs,?_⟩
    rw [he,← hr,Nat.add_comm d r,Function.iterate_add_apply,h.1.2.2,
      ← Function.iterate_add_apply,Nat.add_comm r i]
  by_contra! hn
  refine hl (i+r) (by omega) (by omega) ⟨y,s,hp,?_⟩
  unfold boundary at hn
  rw [← hr,oddCount_add z,h.1.2.2,Nat.cast_add,Nat.cast_add] at hn
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hn]

theorem row_at (hal : (S - (budget + slope*a)) % denom = 0) (hc : Below x S i z d)
    (hv : 16 + (a:ℤ) + oddCount x i - oddCount z d < N)
    (hr : (r : ℤ) < denom) (hm : ((r:ℤ) - boundary x S i z d) % denom = 0) :
    ∃ t < N, row t = r := by
  let v := (a:ℤ) + oddCount x i - oddCount z d
  have hv' : v + 16 < (N:ℤ) := by unfold v; omega
  have hd : -16 ≤ v := by
    have := odd_le z d
    have := hc.1.2.1
    dsimp only [v]
    omega
  let t := (v+16).toNat
  have ht : (t:ℤ)-16 = v := by dsimp only [t]; omega
  have hs : t < N := by omega
  refine ⟨t,hs,?_⟩
  obtain ⟨e,he⟩ := Int.dvd_of_emod_eq_zero hal
  have heq : boundary x S i z d =
      (budget + slope*v) + denom * (e - i + d) := by
    unfold boundary v
    rw [show S = budget + slope*a + denom*e by omega]
    ring
  obtain ⟨c,hc'⟩ := Int.dvd_of_emod_eq_zero hm
  have h₂ : budget + slope*v = (r:ℤ) + denom * (-(e-i+d)-c) := by
    rw [mul_sub denom, mul_neg]
    linarith only [heq,hc']
  unfold row
  rw [ht,h₂,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hr,
    Int.toNat_natCast]

/-- A row prefix with deadline D suffices on the translated observation window. -/
theorem next_contact58 (hD : 120 ≤ D) (hv : Valid 16 F) (ht : LocalValid T)
    (hg : RowsWithin D F T N)
    (hf : ∀ j, i ≤ j → j ≤ i+D → 2^58 ≤ shortcut^[j] x)
    (hal : (S - (budget + slope*a)) % denom = 0)
    (hi : Contact x S i)
    (hr : ∀ y d, Below x S i y d → 16 + (a:ℤ) + oddCount x i - oddCount y d < N) :
    ∃ j > i, j ≤ i+120 ∧ Contact x S j := by
  by_contra! hl
  obtain ⟨z,d,hc,hmin⟩ := least_contact hi
  have high : FiniteWindow.Ground D z := by
    apply FiniteWindow.ground_of_path hc.1
    intro j hj
    rw [← Function.iterate_add_apply,Nat.add_comm j i]
    exact hf (i+j) (by omega) (by omega)
  have hw : Strong120 slope denom (boundary x S i z d) z := by
    intro j hjb y s hy hs hj ht' he
    rcases le_or_gt j d with j0|j1
    · exact boundary_before hc hmin j0 hy hj ht' he
    · exact after120 hc hl j1 hjb hy hs he
  exact no_source hD hv ht hg hc.1.1 high (boundary_above hc) hw
    (fun _ hlt hm => row_at hal hc (hr z d hc) hlt hm)

theorem next_contact (hD : 120 ≤ D) (hv : Valid 16 F) (ht : LocalValid T)
    (hg : RowsWithin D F T N)
    (hf : ∀ j ≤ i+D, 2^60 ≤ shortcut^[j] x)
    (hal : (S - (budget + slope*a)) % denom = 0)
    (hi : Contact x S i)
    (hr : ∀ y d, Below x S i y d → 16 + (a:ℤ) + oddCount x i - oddCount y d < N) :
    ∃ j > i, j ≤ i+120 ∧ Contact x S j :=
  next_contact58 hD hv ht hg (fun j _ hj =>
    le_trans (by decide : 2^58 ≤ (2:ℕ)^60) (hf j hj)) hal hi hr

theorem next_rows (hv : Valid 16 F) (ht : LocalValid T)
    (hg : Bounded.Rows F T N)
    (hf : ∀ j ≤ i+100000, 2^60 ≤ shortcut^[j] x)
    (hal : (S - (budget + slope*a)) % denom = 0)
    (hi : Contact x S i)
    (hr : ∀ y d, Below x S i y d → 16 + (a:ℤ) + oddCount x i - oddCount y d < N) :
    ∃ j > i, j ≤ i+120 ∧ Contact x S j :=
  next_contact (D := 100000) (by decide) hv ht ((rows_iff F T N).mpr hg) hf hal hi hr

theorem certified (hD : 120 ≤ D) (hg : RowsWithin D Eval.head.get local12 N)
    (hf : ∀ j ≤ i+D, 2^60 ≤ shortcut^[j] x)
    (hal : (S - (budget + slope*a)) % denom = 0)
    (hi : Contact x S i)
    (hr : ∀ y d, Below x S i y d → 16 + (a:ℤ) + oddCount x i - oddCount y d < N) :
    ∃ j > i, j ≤ i+120 ∧ Contact x S j :=
  next_contact hD Eval.head_valid local12_valid hg hf hal hi hr

#print axioms least_contact
#print axioms row_at
#print axioms next_contact58
#print axioms next_contact
#print axioms next_rows
#print axioms certified
end Winding.Slope.Short
