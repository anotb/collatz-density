import BoundedBlock

/-! A sparse sequence of contacts, using a prefix of rows or a floor at one date. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

/-- All scan inputs. The first sweep is complete and the second may be partial. -/
structure Data (F T : Table) (N : ℕ) : Prop where
  floor : SmallDescent 48
  front : Valid 16 F
  old : Mixed 97 Q F
  plane : LocalValid T
  rows : Rows F T N

def beta : ℝ := 100000001/100000000

variable {x y z i d j r N : ℕ} {K : ℤ} {F T : Table}

theorem net_at (hf : K ≤ D x i) (hc : Below x K i y d) :
    (oddCount x i:ℤ) - oddCount y d < budget := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have h : K ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount x i :=
    hf.trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left h (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold cut slope denom at h₂
  linarith only [h₁,h₂,floor_lift y]

theorem initial (hu : x%3 ≠ 0) (hf : High x) (hl : b x 0 < (K:ℝ) + beta) : Contact x K 0 := by
  unfold beta at hl
  simp only [SlopeOrigin.b, Function.iterate_zero_apply, oddCount_zero, Nat.cast_zero,
    mul_zero, add_zero, sub_zero] at hl
  refine ⟨x,0,⟨hu,by decide,rfl⟩,?_⟩
  simp only [score, cut, oddCount_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero]
  unfold hgt height_shift
  apply Int.floor_lt.mpr
  have hr := log_le_log (shifted_pos (c := 3/2) le_rfl (hf 0)) (by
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

private theorem after120 (h : Below x K i z d)
    (hl : ∀ t > i, t ≤ i+120 → ¬ Contact x K t) (hj : d < j) (hwin : j ≤ 120)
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
  refine hl (i+r) (by omega) (by omega) ⟨y,s,hp,?_⟩
  unfold point cut at hn
  rw [← hr,oddCount_add z,h.1.2.2,Nat.cast_add,Nat.cast_add] at hn
  unfold cut
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hn]

private theorem row_at (hal : (Q:ℤ) ∣ K) (hc : Below x K i z d)
    (hv : (oddCount x i:ℤ) - oddCount z d + 16 < N)
    (hr : (r : ℤ) < denom) (hm : ((r:ℤ) - point x K i z d) % denom = 0) :
    ∃ t < N, row t = r := by
  let v := (oddCount x i:ℤ) - oddCount z d
  change v + 16 < (N:ℤ) at hv
  have hd : -16 ≤ v := by
    have := odd_le z d
    have := hc.1.2.1
    dsimp only [v]
    omega
  let t := (v+16).toNat
  have ht : (t:ℤ)-16 = v := by dsimp only [t]; omega
  have hs : t < N := by omega
  refine ⟨t,hs,?_⟩
  obtain ⟨e,he⟩ := hal
  have heq : point x K i z d =
      (budget + slope*v) + denom * (e - i + d) := by
    unfold point cut
    rw [he]
    unfold v denom
    ring
  obtain ⟨c,hc'⟩ := Int.dvd_of_emod_eq_zero hm
  have h₂ : budget + slope*v = (r:ℤ) + denom * (-(e-i+d)-c) := by
    rw [mul_sub denom, mul_neg]
    linarith only [heq,hc']
  unfold row
  rw [ht,h₂,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hr,
    Int.toNat_natCast]

/-- The only needed comparisons are through prefix 120 of the least incoming path. -/
theorem next_contact (h : Data F T N) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hi : Contact x K i) (hrow : ∀ z d, Below x K i z d →
      (oddCount x i:ℤ) - oddCount z d + 16 < N) :
    ∃ t > i, t ≤ i+120 ∧ Contact x K t := by
  by_contra! hl
  obtain ⟨z,d,hc,hmin⟩ := least_contact hi
  have hz := hc.1.1
  have high := high_before h.floor hz hc.1.2.2 (high_forward hf i)
  have hw : Strong120 slope denom (Slope.point x K i z d) z := by
    intro j hjb y s hy hD hj ht he
    rcases le_or_gt j d with j0|j1
    · exact point_before hc hmin j0 hy hj ht he
    · exact after120 hc hl j1 hjb hy hD he
  exact no_source h.floor h.front h.plane h.rows hz high (point_above hc) hw
    (fun _ hr hm => row_at hal hc (hrow z d hc) hr hm)

/-- A contact no more than 119 steps ahead, as long as that row prefix is covered. -/
theorem nearby (h : Data F T N) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hc : Contact x K 0) (i : ℕ) (hi : oddCount x i + 16 < N) :
    ∃ t ≥ i, t ≤ i+119 ∧ Contact x K t := by
  induction i with
  | zero => exact ⟨0,le_rfl,by decide,hc⟩
  | succ i ih =>
    rw [oddCount_succ] at hi
    obtain ⟨t,ht,ht',hh⟩ := ih (by omega)
    rcases ht.eq_or_lt with rfl|hlt
    · obtain ⟨t',h₁,h₂,h₃⟩ := next_contact h hf hal hh (by intros; omega)
      exact ⟨t',h₁,by omega,h₃⟩
    exact ⟨t,hlt,by omega,hh⟩

/-- Finite drop. No global minimum or periodicity of the price is assumed. -/
theorem drop (h : Data F T N) (hN : 550000005500016 ≤ N)
    (hu : x%3 ≠ 0) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hb : b x 0 < (K:ℝ) + beta) :
    ∃ t, oddCount x t ≤ 550000005500136 ∧ D x t < K := by
  classical
  have first := initial hu hf hb
  by_cases hz : D x 0 < K
  · exact ⟨0,by simp,hz⟩
  have bound : ∀ t, Contact x K t → K ≤ D x t → oddCount x t < 550000005500016 := by
    rintro t ⟨z,d,hc⟩ hd
    have hv := net_at hd hc
    have := odd_le z d
    have := hc.1.2.1
    unfold budget at hv
    omega
  let A := (range (2*550000005500016+x)).filter (fun t => Contact x K t ∧ K ≤ D x t)
  have mem (t) : t ∈ A ↔ Contact x K t ∧ K ≤ D x t := by
    rw [mem_filter,mem_range]
    exact ⟨fun v => v.2,fun v => ⟨by
      have := bound t v.1 v.2
      have := time_bound hf t
      omega,v⟩⟩
  have ne : A.Nonempty := ⟨0,(mem 0).mpr ⟨first,not_lt.mp hz⟩⟩
  let i := A.max' ne
  obtain ⟨hi,hd⟩ := (mem i).mp (A.max'_mem ne)
  obtain ⟨j,hj,hj',hc⟩ := next_contact h hf hal hi (by
    intro z d hc
    have hw := net_at hd hc
    unfold budget at hw
    omega)
  refine ⟨j,?_,?_⟩
  · have hi' := bound i hi hd
    have he := oddCount_add x i (j-i)
    rw [Nat.add_sub_of_le hj.le] at he
    have := odd_le (shortcut^[i] x) (j-i)
    omega
  by_contra! hbad
  exact hj.not_ge (A.le_max' _ ((mem _).mpr ⟨hc,hbad⟩))

#print axioms initial
#print axioms next_contact
#print axioms nearby
#print axioms drop
end
end Winding.Slope.Bounded
