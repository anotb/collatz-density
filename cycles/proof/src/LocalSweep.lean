import LocalBlock
import MovingPeriod

/-!
# Mixing stronger local words into the moving sweep

The earlier sweep exposes the grid residue and the decoded integer.
The residue and the floor inequality identify the correct side of the
dyadic boundary, which suffices to recover the initial upper credit.
-/
namespace Winding.Slope
open History History.OpenPath Shift

def LocalPass (F T : Table) (m N : ℕ) : Prop :=
  mask15 (m % 256) = true ∧ keep8 (m / 256 % 64) = true ∧
  digit m < F (address m 16) ∧ decode m % 3 ≠ 0 ∧
  LocalKeep T (decode m) (initial (digit m)) N

def LocalCell (F T : Table) (m : ℕ) : Prop :=
  ∃ N, 2 ≤ N ∧ N ≤ 10 ∧ (LocalPass F T m N → Cleared m)

/-- Each grid cell independently uses the old profile, the 16-step
front alone, or the same front with the local word prices. -/
def LocalMixed (F T : Table) : Prop :=
  ∀ t < count, ∃ u < 2^128, Mantissa denom.toNat (row t) u ∧
    ∀ b, 47 ≤ b → b < 101 → OldCell (sample u b) ∨
      NewCell F (sample u b) ∨ LocalCell F T (sample u b)

variable {x z b r u : ℕ} {q a K : ℤ} {F T : Table}

namespace Local
private theorem upper_boundary (hq : 0 < q) (hf : High z) (ha : hgt q z < a)
    (hm : ((r:ℤ)-a)%q = 0) (he : Encloses (2^b * grid q r) (Shift.point u b))
    (hc : Common z (scaled (Shift.point u b))) :
    Upper q a z 0 (initial (digit (scaled (Shift.point u b)))) := by
  let U := Shift.point u b
  let Y := 2^b * grid q r
  have hp := grid_pos q (r:ℤ)
  have hpos : 0 ≤ 128 * U := by
    have : 0 < U := lt_of_lt_of_le (by positivity : 0 < Y) he.1
    positivity
  have hz : z = 4 * (scaled U / 256) + 3 := hc.1.symm
  have heq : (z:ℝ) = 4 * ((scaled U / 256 : ℕ):ℝ) + 3 := by exact_mod_cast hz
  have hupper : (scaled U:ℝ) < 256 * ((scaled U / 256 : ℕ):ℝ) + 256 := by
    exact_mod_cast (show scaled U < 256 * (scaled U / 256) + 256 by omega)
  have hfloor : (2:ℝ)^48 ≤ z := by exact_mod_cast (show 2^48 ≤ z from hf 0)
  have hlt : Y < (z:ℝ) - 3/2 := by
    have hU : 128 * U < (scaled U:ℝ)+1 := Nat.lt_floor_add_one _
    have hYU : Y ≤ U := he.1
    linarith only [hU,hYU,heq,hupper,hfloor]
  have hY : grid q (q*(b:ℤ)+r) = Y := by
    rw [grid_mul,grid_pow,grid_q hq]
  have hidx : q*(b:ℤ)+r < a := by
    by_contra! h
    have hh := (height_spec (c := 3/2) le_rfl hq (hf 0)).2.trans_le
      (grid_mono hq (Int.add_one_le_iff.mpr ha))
    exact hlt.not_ge (by rw [← hY]; exact (hh.trans_le (grid_mono hq h)).le)
  obtain ⟨c,hc'⟩ := Int.dvd_of_emod_eq_zero hm
  have hn : 0 < -(b:ℤ)-c := pos_of_mul_pos_right
    (show 0 < q * (-(b:ℤ)-c) by linarith only [hc',hidx]) hq.le
  have hb : q + (q*(b:ℤ)+r) ≤ a := by
    linarith only [hc',mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hn) hq.le]
  have hlow := grid_mono hq hb
  rw [grid_mul,hY,grid_q hq] at hlow
  have hb' : 96 ≤ scaled U % 256 ∧ scaled U % 256 ≤ 149 :=
    (mask15_table ⟨_, Nat.mod_lt _ (by decide)⟩).mp
      (hc.2.1 8 0 (by decide) (by decide)).1
  have hbyte : (scaled U:ℝ) =
      256 * ((scaled U / 256 : ℕ):ℝ) + 96 + digit (scaled U) := by
    exact_mod_cast (show scaled U = 256*(scaled U/256)+96+digit (scaled U)
      by unfold digit; omega)
  have hd : (digit (scaled U):ℝ) - 1/256 ≤ 128 * delta z Y := by
    have herr : U - Y ≤ 1/32768 := he.2
    have hbase : (scaled U:ℝ) ≤ 128 * U := Nat.floor_le hpos
    unfold delta
    linarith only [herr,hbyte,heq,hbase]
  have hi := (initial_bound (by unfold digit; omega) hd).2
  have : 2048 * ((z:ℝ)-grid q a) ≤ initial (digit (scaled U)) := by
    linarith only [hi,hlow]
  simpa only [Upper,coeff,offset,oddCount_zero,pow_zero,Nat.cast_one,Nat.cast_zero,
    one_mul,add_zero] using this

private theorem growth : 3 < grid denom slope := by
  have hq := denom_pos
  have hqr : 0 < (denom : ℝ) := by exact_mod_cast hq
  have hcap := height_cap
  unfold Cap at hcap
  have hd : 0 < excess slope denom := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (denom : ℝ)).trans hcap) (by positivity)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by norm_num)
    (lt_add_of_pos_right _ (div_pos hd hqr))) (grid_growth slope hq)

theorem swept (hs : SmallDescent 48) (h : SlopeOrigin.Origin x K)
    (hv : Valid 16 F) (htab : LocalValid T) :
    ∃ z t b : ℕ, High z ∧ t < count ∧ 47 ≤ b ∧ b < 101 ∧
      ∀ u, Mantissa denom.toNat (row t) u →
        Common z (sample u b) ∧ ∀ N ≤ 10, LocalPass F T (sample u b) N := by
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
  refine ⟨z,t,b,hf,ht,hb,hb',?_⟩
  intro u hm'
  rw [he] at hm'
  have hcom := hu u hm'
  refine ⟨hcom,?_⟩
  have hencl := point_encloses (show 0 < denom.toNat by decide) hm' (show b ≤ 106 by omega)
  rw [Int.toNat_of_nonneg denom_pos.le] at hencl
  rw [sample_eq u (by omega)] at hcom ⊢
  have hi' := upper_boundary denom_pos hf (point_above hc) hm hencl hcom
  have ho : z%2 = 1 := by rw [← hcom.1]; unfold decode; omega
  intro N hn
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hcom.2.2 16 N F (by decide) le_rfl hn hv
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [hcom.1]
  exact device hs denom_pos growth hz ho hf hw htab hn hi' rfl

theorem no_origin (hs : SmallDescent 48) (hv : Valid 16 F) (htab : LocalValid T)
    (hg : LocalMixed F T) (h : SlopeOrigin.Origin x K) : False := by
  obtain ⟨z,t,b,hf,ht,hb,hb',hw⟩ := swept hs h hv htab
  obtain ⟨u,_,hu,hc⟩ := hg t ht
  obtain ⟨⟨he,old,new⟩,localPass⟩ := hw u hu
  have hd : Cleared (sample u b) := by
    rcases hc b hb hb' with ⟨L,N,hL,_,_,hn,ha⟩ | ⟨N,_,hn,ha⟩ | ⟨N,_,hn,ha⟩
    · exact ha (old L N (by omega) hn)
    · exact ha (new 16 N F (by decide) le_rfl hn hv)
    · exact ha (localPass N hn)
  obtain ⟨j,_,hj⟩ := hd
  rw [he] at hj
  exact hj.not_ge (hf j)
end Local

theorem strict97_local {k : ℕ} {w a : ℕ → ℕ} (C : Cycle k w a)
    (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i)
    (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (htab : LocalValid T) (hg : LocalMixed F T) :
    (clock k a : ℤ)*Q < (k:ℤ)*P := by
  refine lt_of_le_of_ne (mixed_rate C ho hnt hs (by decide) cap97 (by decide) hv hm) ?_
  intro he
  obtain ⟨_,_,K,h⟩ := SlopeOrigin.exists_origin C ho hnt hs hv hm he
  exact Local.no_origin hs hv htab hg h

#print axioms Local.swept
#print axioms Local.no_origin
#print axioms strict97_local
end Winding.Slope
