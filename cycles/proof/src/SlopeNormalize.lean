import SlopeProducts

/-!
# Recovering the final binary exponent

Only the final modular residue needs to be nonzero. With q at most
2^100, the neighboring exact mantissas are more than 64 units from
either end of the normalized range. The total carry is thus forced.
-/
namespace Winding.SlopeProducts
open Shift Real
noncomputable section

variable {q r s a b c i j k : ℕ}

private theorem grid_one (q r : ℕ) : 1 ≤ grid q r := by
  unfold grid
  exact one_le_rpow (by norm_num) (by positivity)

theorem room (hq : q ≤ 2^100) (hr : r < q) :
    (D:ℝ) * grid q r + 64 < 2^128 := by
  let g := grid q r
  have hg : 0 < g := grid_pos _ _
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
  have hq' : (q : ℝ) ≤ 2^100 := by exact_mod_cast hq
  have hlog : log (2 / g) = ((q : ℝ) - r) * log 2 / q := by
    rw [log_div (by norm_num) hg.ne']
    unfold g grid
    rw [log_rpow (by norm_num),Int.cast_natCast,Int.cast_natCast]
    field_simp
  have ht := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hg)
  rw [hlog,show 2 / g - 1 = (2 - g) / g by field_simp,
    div_le_div_iff₀ hqr hg] at ht
  have hgap : (1 : ℝ) / 2 < (2 - g) * q := by
    calc
      (1 : ℝ) / 2 < log 2 := by linarith only [log_intervals.1]
      _ ≤ ((q : ℝ) - r) * log 2 * g := by
        have h := one_le_mul_of_one_le_of_one_le
          (show 1 ≤ (q : ℝ) - r by linarith only [hr']) (grid_one q r)
        have hl := mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1 : ℝ) < 2)).le
        unfold g
        linarith only [hl]
      _ ≤ _ := ht
  have hd : 0 ≤ 2 - g := by
    exact (pos_of_mul_pos_left ((by norm_num : (0 : ℝ) < 1 / 2).trans hgap) hqr.le).le
  have h := hgap.trans_le (mul_le_mul_of_nonneg_left hq' hd)
  change (((2 : ℕ)^127 : ℕ) : ℝ)*g + 64 < 2^128
  push_cast
  linarith only [h]

theorem gap (hq : q ≤ 2^100) (hr : r < q) (hpos : 0 < r) :
    (D:ℝ) + 64 < (D:ℝ) * grid q r := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq' : (q:ℝ) ≤ 2^100 := by exact_mod_cast hq
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hpos
  have ht := log_le_sub_one_of_pos (grid_pos q r)
  have he : log (grid q r) = ((r:ℝ)*log 2)/q := by
    unfold grid
    rw [log_rpow (by norm_num),Int.cast_natCast,Int.cast_natCast,div_mul_eq_mul_div]
  rw [he,div_le_iff₀ hp] at ht
  have hl := ht.trans (mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr (grid_one q r)))
  have hh := mul_le_mul_of_nonneg_right hr' (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold D
  push_cast
  linarith only [hl,hh,log_intervals.1]

theorem split (hq : 0 < q) (s : ℕ) :
    grid q s = ((2^(s/q) : ℕ) : ℝ) * grid q (s%q : ℕ) := by
  have he : (s:ℤ) = (q:ℤ)*(s/q : ℕ) + (s%q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod s q).symm
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  rw [he,grid_mul,grid_pow,grid_q hq',Nat.cast_pow,Nat.cast_ofNat]

private theorem unique_power {j t : ℕ} (he : t < 2*2^j) (hf : 2^j < 2*t)
    (ht : t = 1 ∨ t = 2 ∨ t = 4) (hj : j < 3) : t = 2^j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> norm_num at * <;> omega

private theorem same_exponent {t d v : ℕ} {g : ℝ} (h : Normal v)
    (ht : t = 1 ∨ t = 2 ∨ t = 4) (hd : d < 3)
    (gl : (D : ℝ) + 64 < (D : ℝ)*g) (gu : (D:ℝ)*g + 64 < 2^128)
    (lo : (t:ℝ)*v ≤ (D:ℝ)*(((2^d:ℕ):ℝ)*g))
    (hi : (D:ℝ)*(((2^d:ℕ):ℝ)*g) - (t:ℝ)*v ≤ 36) : t = 2^d := by
  have hp : (1:ℝ) ≤ ((2^d:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ (2:ℕ)^d from Nat.one_le_pow _ _ (by decide))
  have hz : (0:ℝ) < ((2^d:ℕ):ℝ) := zero_lt_one.trans_le hp
  have hu : (t:ℝ)*v < 2*((2^d:ℕ):ℝ)*D := by
    have htwo : (2:ℝ)^128 = 2 * D := by norm_num [D]
    rw [htwo] at gu
    linarith only [lo,mul_lt_mul_of_pos_left gu hz,hz]
  have hl : ((2^d:ℕ):ℝ)*D < (t:ℝ)*v := by
    linarith only [hi,mul_lt_mul_of_pos_left gl hz,hp]
  have hu' : t*v < 2*2^d*D := by exact_mod_cast hu
  have hl' : 2^d*D < t*v := by exact_mod_cast hl
  apply unique_power _ _ ht hd
  · exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left t h.1).trans_lt hu')
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    exact hl'.trans_le ((Nat.mul_le_mul_left t h.2.le).trans_eq (by ring))

/-- The exact row exponent is recovered from the two normalization decisions. -/
theorem carry_exact (hq : q ≤ 2^100) (hi : i < q) (hj : j < q) (hk : k < q)
    (hr : 0 < (i + (j+k)) % q)
    (ha : Entry q i a) (hb : Entry q j b) (hc : Entry q k c) :
    totalCarry a b c = 2^((i+(j+k))/q) := by
  have hp : 0 < q := by omega
  have hd : (i+(j+k))/q < 3 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have ht : totalCarry a b c = 1 ∨ totalCarry a b c = 2 ∨ totalCarry a b c = 4 := by
    unfold totalCarry
    rcases carry_range b c with h|h <;> rcases carry_range a (fold b c) with h'|h' <;>
      rw [h,h'] <;> decide
  obtain ⟨hn,hl,hu⟩ := combined_bounds hi hj hk ha hb hc
  rw [split hp] at hl hu
  exact same_exponent hn ht hd (gap hq (Nat.mod_lt _ hp) hr) (room hq (Nat.mod_lt _ hp)) hl hu

theorem normalized (hq : q ≤ 2^100) (hi : i < q) (hj : j < q) (hk : k < q)
    (hr : 0 < (i + (j+k)) % q)
    (ha : Entry q i a) (hb : Entry q j b) (hc : Entry q k c) :
    let r := (i+(j+k))%q
    let v := combined a b c
    (v:ℝ) ≤ (D:ℝ)*grid q r ∧ (D:ℝ)*grid q r ≤ (v:ℝ)+36 ∧
      v+64 < 2^128 ∧ Mantissa q r (v+64) := by
  intro r v
  have hp : 0 < q := by omega
  have he := carry_exact hq hi hj hk hr ha hb hc
  obtain ⟨_,hl,hu⟩ := combined_bounds hi hj hk ha hb hc
  rw [split hp,← he] at hl hu
  have ht : 1 ≤ (totalCarry a b c:ℝ) := by
    rw [he]
    exact_mod_cast (show 1 ≤ (2:ℕ)^((i+(j+k))/q) from Nat.one_le_pow _ _ (by decide))
  have lo : (v:ℝ) ≤ (D:ℝ)*grid q r := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht)
    unfold v r
    linarith only [hl]
  have hi' : (D:ℝ)*grid q r ≤ (v:ℝ)+36 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht)
    unfold v r
    linarith only [hu,ht]
  have hs : (D:ℝ)*grid q r + 64 < 2^128 := room hq (Nat.mod_lt _ hp)
  have hv : (v:ℝ) + 64 < 2^128 := by linarith only [lo,hs]
  refine ⟨lo,hi',by exact_mod_cast hv,?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hp
  have hpow : ((D:ℝ)*grid q r)^q = 2^(127*q+r) := by
    unfold D grid
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,Int.cast_natCast,Int.cast_natCast,
      ← rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ hq'.ne',rpow_natCast,pow_add]
  unfold Mantissa
  rw [Nat.add_sub_cancel]
  have low := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) v) lo q
  have high := pow_le_pow_left₀ ((Nat.cast_nonneg (α:=ℝ) v).trans lo)
    (show (D:ℝ)*grid q r ≤ (v:ℝ)+64 by linarith only [hi']) q
  rw [hpow] at low high
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

#print axioms room
#print axioms gap
#print axioms split
#print axioms carry_exact
#print axioms normalized
end
end Winding.SlopeProducts
