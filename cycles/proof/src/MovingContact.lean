import MovingFloor
import SlopeOrigin

/-!
# Last contact below the line

The new observation is a cut moving at a rate just above log₂ 3.
Take the last date at which an incoming path lies below the cut.
Among all such paths ending there use one of least ordinary length.
-/
namespace Winding.Slope
open History History.OpenPath Shift Real Finset
noncomputable section

variable {x y z i d j : ℕ} {K : ℤ}

theorem initial_contact (h : SlopeOrigin.Origin x K) : Contact x K 0 := by
  have hl := h.upper 0
  simp only [SlopeOrigin.b, Function.iterate_zero_apply, oddCount_zero, Nat.cast_zero,
    mul_zero, add_zero, sub_zero] at hl
  refine ⟨x,0,⟨h.unit,by decide,rfl⟩,?_⟩
  simp only [score, cut, oddCount_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero]
  unfold hgt height_shift
  apply Int.floor_lt.mpr
  have hr := log_le_log (shifted_pos (c := 3/2) le_rfl (h.high 0)) (by
    exact sub_le_self _ (show (0:ℝ) ≤ 3/2 by norm_num))
  rw [Function.iterate_zero_apply] at hr
  have he : log (x:ℝ)/ell = Q * log x / log 2 := by
    rw [ell,div_div_eq_mul_div]
    ring
  rw [he] at hl
  have hp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have h₁ := (div_lt_iff₀ hp).mp hl
  rw [div_lt_iff₀ hp]
  norm_num [denom, M, Q, budget] at h₁ ⊢
  linarith only [h₁,hr]

theorem contact_end (h : SlopeOrigin.Origin x K) :
    ∃ t, Contact x K t ∧ ∀ j > t, ¬ Contact x K j := by
  classical
  have hb : ∀ t, Contact x K t → t < 2 * count + x := by
    rintro t ⟨y,d,hd⟩
    have hh := net_bound h.lower hd
    have h₁ := time_bound h.high t
    have h₂ := odd_le y d
    have h₃ := hd.1.2.1
    unfold count budget at *
    omega
  let A := (range (2*count+x)).filter (Contact x K)
  have mem (t) : t ∈ A ↔ Contact x K t := by
    rw [mem_filter,mem_range]
    exact ⟨fun v => v.2,fun v => ⟨hb t v,v⟩⟩
  have ne : A.Nonempty := ⟨0,(mem 0).mpr (initial_contact h)⟩
  exact ⟨A.max' ne,(mem _).mp (A.max'_mem ne),fun t ht hc =>
    ht.not_ge (A.le_max' _ ((mem _).mpr hc))⟩

theorem least_contact (hc : Contact x K i) :
    ∃ z d, Below x K i z d ∧ ∀ y s, Below x K i y s → size z d ≤ size y s := by
  classical
  have ex : ∃ k, ∃ z d, Below x K i z d ∧ size z d = k := by
    obtain ⟨z,d,h⟩ := hc
    exact ⟨_,z,d,h,rfl⟩
  obtain ⟨z,d,h,e⟩ := Nat.find_spec ex
  exact ⟨z,d,h,fun y s hy => e ▸ Nat.find_min' ex ⟨y,s,hy,rfl⟩⟩

def point (x : ℕ) (K : ℤ) (i z d : ℕ) : ℤ :=
  cut x K i - slope * oddCount z d + denom*d

theorem point_above (h : Below x K i z d) : hgt denom z < point x K i z d := by
  have hc := h.2
  unfold score at hc
  unfold point
  omega

theorem point_before (h : Below x K i z d)
    (hm : ∀ y s, Below x K i y s → size z d ≤ size y s)
    (hj : j ≤ d) {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ j)
    (ht : size y s < size z j) (he : shortcut^[s] y = shortcut^[j] z) :
    point x K i z d + slope * oddCount z j - denom*j ≤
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
  unfold point at hn
  rw [← hr,oddCount_add,he.symm,Nat.cast_add,Nat.cast_add] at hn
  rw [score_add]
  linarith only [hn]

theorem point_after (h : Below x K i z d)
    (hl : ∀ t > i, ¬ Contact x K t) (hj : d < j)
    {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ 16) (he : shortcut^[s] y = shortcut^[j] z) :
    point x K i z d + slope * oddCount z j - denom*j ≤
        score (hgt denom) slope denom y s := by
  let r := j-d
  have hr : d+r = j := by unfold r; omega
  have hp : Path 16 (shortcut^[i+r] x) y s := by
    refine ⟨hy,hs,?_⟩
    rw [he,← hr,Nat.add_comm d r,Function.iterate_add_apply,h.1.2.2,
      ← Function.iterate_add_apply,Nat.add_comm r i]
  by_contra! hn
  refine hl (i+r) (by omega) ⟨y,s,hp,?_⟩
  unfold point cut at hn
  rw [← hr,oddCount_add z,h.1.2.2,Nat.cast_add,Nat.cast_add] at hn
  unfold cut
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hn]

#print axioms initial_contact
#print axioms contact_end
#print axioms point_before
#print axioms point_after
end
end Winding.Slope
