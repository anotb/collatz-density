import MovingContact
import SlopeWitness

/-!
# The short list for the equality case

Only a segment of the refined grid has to be inspected. The last
time below the cut fixes the row by the *net* odd count, after
deducting the odd count in the incoming path.
-/
namespace Winding.Slope
open History History.OpenPath Shift

def row (z : ℕ) : ℕ := ((budget + slope*((z:ℤ) - 16)) % denom).toNat

def Scanned (F : Table) : Prop :=
  ∀ z < count, ∃ u < 2^128, Mantissa denom.toNat (row z) u ∧
    ∀ b, 47 ≤ b → b < 101 →
      OldCell (sample u b) ∨ NewCell F (sample u b)

variable {x i z d r : ℕ} {K : ℤ} {F : Table}

theorem row_of_point (h : SlopeOrigin.Origin x K) (hc : Below x K i z d)
    (hr : (r : ℤ) < denom) (hm : ((r:ℤ) - point x K i z d) % denom = 0) :
    ∃ t < count, row t = r := by
  let v := (oddCount x i:ℤ) - oddCount z d
  have hv : v < budget := net_bound h.lower hc
  have hd : -16 ≤ v := by
    have := odd_le z d
    have := hc.1.2.1
    dsimp only [v]
    omega
  let t := (v+16).toNat
  have ht : (t:ℤ)-16 = v := by dsimp only [t]; omega
  have hs : t < count := by unfold count; unfold budget at hv; omega
  refine ⟨t,hs,?_⟩
  obtain ⟨e,he⟩ := h.aligned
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

theorem swept_source (hs : SmallDescent 48) (h : SlopeOrigin.Origin x K) :
    ∃ z t b : ℕ, High z ∧ t < count ∧ 47 ≤ b ∧ b < 101 ∧
      ∀ u, Mantissa denom.toNat (row t) u → Common z (sample u b) := by
  obtain ⟨i,hi,hl⟩ := contact_end h
  obtain ⟨z,d,hc,hmin⟩ := least_contact hi
  have hz := hc.1.1
  have hf := high_before hs hz hc.1.2.2 (high_forward h.high i)
  have hw : Strong slope denom (point x K i z d) z := by
    intro j y s hy hD hj ht he
    rcases le_or_gt j d with j0|j1
    · exact point_before hc hmin j0 hy hj ht he
    · exact point_after hc hl j1 hy hD he
  obtain ⟨b,r,hb,hb',hr,hm,hu⟩ :=
    source hs denom_pos height_cap (by decide) hz hf (point_above hc) hw
  obtain ⟨t,ht,he⟩ := row_of_point h hc hr hm
  exact ⟨z,t,b,hf,ht,hb,hb',he ▸ hu⟩

theorem no_origin (hs : SmallDescent 48) (hv : Valid 16 F) (hg : Scanned F)
    (h : SlopeOrigin.Origin x K) : False := by
  obtain ⟨z,t,b,hf,ht,hb,hb',hw⟩ := swept_source hs h
  obtain ⟨u,_,hu,hc⟩ := hg t ht
  obtain ⟨he,old,new⟩ := hw u hu
  have hd : Cleared (sample u b) := by
    rcases hc b hb hb' with ⟨L,N,hL,_,_,hn,ha⟩ | ⟨N,_,hn,ha⟩
    · exact ha (old L N (by omega) hn)
    · exact ha (new 16 N F (by decide) le_rfl hn hv)
  obtain ⟨j,_,hj⟩ := hd
  rw [he] at hj
  exact hj.not_ge (hf j)

theorem strict97 {k : ℕ} {w a : ℕ → ℕ} (C : Cycle k w a)
    (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i)
    (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hg : Scanned F) :
    (clock k a : ℤ)*Q < (k:ℤ)*P := by
  refine lt_of_le_of_ne (mixed_rate C ho hnt hs (by decide) cap97 (by decide) hv hm) ?_
  intro he
  obtain ⟨_,_,K,h⟩ := SlopeOrigin.exists_origin C ho hnt hs hv hm he
  exact no_origin hs hv hg h

#print axioms row_of_point
#print axioms swept_source
#print axioms no_origin
#print axioms strict97
end Winding.Slope
