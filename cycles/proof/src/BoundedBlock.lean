import BoundedSlope

/-! The last comparison in ten blocks is at shortcut 120. -/
namespace Winding.Slope.Bounded
open History Shift Local
variable {p q a : ℤ} {z i j y s w N d : ℕ} {F T : Table}

/-- Strictness comes from the positive difference in the two odd counts. -/
private theorem endpoint (hs : SmallDescent 48) (hq : 0 < q) (hR : 3 < grid q p)
    (hf : High z) (hc : Strong120 p q a z) (hy : y%3 ≠ 0)
    (hD : s ≤ 16) (hlen : s ≤ i) (ht : oddCount y s < oddCount z i)
    (he : shortcut^[s] y = shortcut^[i] z) (hi : i ≤ 120) :
    2^(i-s) * (2 * (offset y s : ℝ) + 3 * coeff y s) <
      2 * ((coeff z i : ℝ) * ((z : ℝ) - grid q a) + offset z i) := by
  have h := hc i hi y s hy hD hlen (by unfold size; omega) he
  have hhi := high_before hs hy he (high_forward hf i)
  have hint : a + p * ((oddCount z i - oddCount y s : ℕ) : ℤ) ≤
      hgt q y + q * ((i - s : ℕ) : ℤ) := by
    rw [Int.natCast_sub ht.le, Int.natCast_sub hlen]
    unfold score at h
    linarith only [h]
  have hh := grid_mono hq hint
  rw [grid_mul, grid_pow, grid_mul q (hgt q y), grid_pow, grid_q hq,
    mul_comm (grid q a), mul_comm (grid q (hgt q y))] at hh
  have hpow : (3 : ℝ)^(oddCount z i - oddCount y s) <
      grid q p ^ (oddCount z i - oddCount y s) :=
    pow_lt_pow_left₀ hR (by norm_num) (by omega)
  have hb := ((mul_lt_mul_of_pos_right hpow (grid_pos q a)).trans_le hh).trans_le
    (mul_le_mul_of_nonneg_left
      (height_spec (c := 3/2) le_rfl hq (hhi 0)).1 (by positivity))
  have hsplit : (coeff z i : ℝ) =
      (coeff y s : ℝ) * (3 : ℝ)^(oddCount z i - oddCount y s) := by
    unfold coeff
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le ht.le]
  have hp : (coeff z i : ℝ) * grid q a <
      2^(i-s) * ((coeff y s : ℝ) * ((y : ℝ)-3/2)) := by
    rw [hsplit, mul_assoc, mul_left_comm ((2 : ℝ)^(i-s))]
    exact mul_lt_mul_of_pos_left hb (by exact_mod_cast coeff_pos y s)
  have hnat : coeff z i * z + offset z i =
      2^(i-s) * (coeff y s * y + offset y s) := by
    unfold coeff
    rw [← affine, ← affine, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen]
  have ha : (coeff z i : ℝ) * z + offset z i =
      2^(i-s) * ((coeff y s : ℝ) * y + offset y s) := by exact_mod_cast hnat
  linarith only [ha,hp]

private theorem lift (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : High z)
    (hj : 0 < j) (hj' : j ≤ 12) {t : Trace}
    (hm : t = ⟨0,0,1⟩ ∨ Match j (shortcut^[i] z % 2^j) t) :
    t.len ≤ j ∧ ∃ y, y%3 ≠ 0 ∧ shortcut^[t.len] y = shortcut^[i+j] z ∧
      coeff y t.len = coeff t.bits t.len ∧ offset y t.len = offset t.bits t.len ∧
      oddCount y t.len < oddCount z (i+j) := by
  rcases hm with rfl | h
  · refine ⟨Nat.zero_le _,shortcut^[i+j] z,unit_forward hz _,rfl,
      by simp [coeff],by simp [offset],?_⟩
    change oddCount _ 0 < oddCount z (i+j)
    have hl := oddCount_add z 1 (i+j-1)
    rw [show 1+(i+j-1) = i+j by omega,oddCount_one,ho] at hl
    rw [oddCount_zero]
    omega
  obtain ⟨y,hy,he,hp,hd,ht⟩ := lift_history (by omega) rfl h (high_forward hf i j)
  refine ⟨h.1,y,hy,?_,hp,hd,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact he
  rw [oddCount_add]
  omega

theorem row_pass (hs : SmallDescent 48) (hq : 0 < q) (hR : 3 < grid q p)
    (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : High z) (hc : Strong120 p q a z)
    (hu : Upper q a z i w) (hwin : i+12 ≤ 120) {v : ℕ} (hv : LocalRow (shortcut^[i] z % 4096) v) :
    v ≤ w := by
  obtain ⟨j,hj,hj',t,hm,ht⟩ := hv
  have hdvd : 2^j ∣ (4096:ℕ) := pow_dvd_pow 2 hj'
  rw [Nat.mod_mod_of_dvd _ hdvd] at hm
  obtain ⟨hlen,y,hy,he,hp,hd,hcount⟩ := lift hz ho hf hj hj' hm
  have hh := endpoint hs hq hR hf hc hy (by omega) (by omega) hcount he (by omega)
  rw [Nat.add_sub_assoc hlen, pow_add, hp,hd,coeff_add,offset_add] at hh
  push_cast at hh
  unfold Upper at hu
  have hreal : 2048 * (weight j t : ℝ) <
      2 * ((coeff (shortcut^[i] z) j : ℝ) * w + 2048 * offset (shortcut^[i] z) j) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2 : ℝ)^i)
    unfold weight
    push_cast
    linarith only [hh,mul_le_mul_of_nonneg_left hu
      (Nat.cast_nonneg (α := ℝ) (coeff (shortcut^[i] z) j))]
  have hnat : 2048 * weight j t <
      2 * (coeff (shortcut^[i] z) j * w + 2048 * offset (shortcut^[i] z) j) := by
    exact_mod_cast hreal
  obtain ⟨hp',hd'⟩ := residue (shortcut^[i] z) 12 j hj'
  rw [hp',hd'] at hnat
  by_contra! h
  exact hnat.not_ge ((Nat.mul_le_mul_left 2 (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (show w ≤ v-1 by omega)) _)).trans ht)

private theorem same_low {x y n : ℕ} (h : x % 2^(12*(n+1)) = y % 2^(12*(n+1))) :
    x%4096 = y%4096 := by
  have hd : 4096 ∣ (2:ℕ)^(12*(n+1)) := pow_dvd_pow 2 (show 12 ≤ 12*(n+1) by omega)
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd,h]

private theorem same_jump {x y n : ℕ} (h : x % 2^(12*(n+1)) = y % 2^(12*(n+1))) :
    nextZ x % 2^(12*n) = nextZ y % 2^(12*n) := by
  have hl := same_low h
  have hq : x / 4096 % 2^(12*n) = y / 4096 % 2^(12*n) := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    rw [show 12*(n+1) = 12 + 12*n by omega, pow_add] at h
    exact congrArg (fun t : ℕ => t / 4096) h
  unfold nextZ
  rw [hl,Nat.add_mod,Nat.add_mod (coeff _ _ * (y / 4096)),
    Nat.mul_mod,Nat.mul_mod _ (y / 4096),hq]

theorem device (hs : SmallDescent 48) (hq : 0 < q) (hR : 3 < grid q p)
    (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : High z) (hc : Strong120 p q a z)
    (hv : LocalValid T) (hn : N ≤ 10) (hwin : i+12*N ≤ 120) (hu : Upper q a z i w)
    (hd : d % 2^(12*N) = (shortcut^[i] z) % 2^(12*N)) :
    LocalKeep T d w N := by
  induction N generalizing i d w with
  | zero => trivial
  | succ N ih =>
    have hl := same_low hd
    refine ⟨?_, Or.inr ?_⟩
    · rw [hl]
      exact row_pass hs hq hR hz ho hf hc hu (by omega) (hv _ (Nat.mod_lt _ (by decide))).2
    have hnw : nextW d w = nextW (shortcut^[i] z) w := by unfold nextW; rw [hl]
    rw [hnw]
    apply ih (by omega) (by omega) (upper_step hu)
    rw [Nat.add_comm i 12,Function.iterate_add_apply,← nextZ_eq]
    unfold reducedJump
    split
    · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*N ≤ 64 by omega))]
      apply same_jump
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*(N+1) ≤ 64 by omega))]
      exact hd
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*N ≤ 128 by omega))]
    exact same_jump hd

private theorem growth : 3 < grid denom slope := by
  have hq := denom_pos
  have hqr : 0 < (denom : ℝ) := by exact_mod_cast hq
  have hcap := height_cap
  unfold Cap at hcap
  have hd : 0 < excess slope denom := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (denom : ℝ)).trans hcap) (by positivity)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by norm_num)
    (lt_add_of_pos_right _ (div_pos hd hqr))) (grid_growth slope hq)

/-- A prefix of the scheduled rows, with the same profiles and height range. -/
def Rows (F T : Table) (N : ℕ) : Prop :=
  ∀ t < N, ∃ u < 2^128, Mantissa denom.toNat (row t) u ∧
    ∀ b, 47 ≤ b → b < 101 → OldCell (sample u b) ∨
      NewCell F (sample u b) ∨ LocalCell F T (sample u b)

theorem no_source (hs : SmallDescent 48) (hv : Valid 16 F) (htab : LocalValid T)
    (hg : Rows F T N) (hz : z%3 ≠ 0) (hf : High z) (ha : hgt denom z < a)
    (hw : Strong120 slope denom a z)
    (hrw : ∀ r : ℕ, (r:ℤ) < denom → ((r:ℤ)-a)%denom = 0 → ∃ t < N, row t = r) :
    False := by
  obtain ⟨b,r,hb,hb',hr,hm,hu⟩ :=
    source hs denom_pos height_cap (by decide) hz hf ha hw
  obtain ⟨t,ht,he⟩ := hrw r hr hm
  obtain ⟨u,_,hm',hc⟩ := hg t ht
  rw [he] at hm'
  obtain ⟨⟨hdec,old,new⟩,hi⟩ := hu u hm'
  have hd : Cleared (sample u b) := by
    rcases hc b hb hb' with ⟨L,n,hL,hL',_,hn,ha'⟩ | ⟨n,_,hn,ha'⟩ | ⟨n,_,hn,ha'⟩
    · exact ha' (old L n (by omega) hL' hn)
    · exact ha' (new 16 n F (by decide) le_rfl hn hv)
    apply ha'
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := new 16 n F (by decide) le_rfl hn hv
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    rw [hdec]
    have ho : z%2 = 1 := by rw [← hdec]; unfold decode; omega
    have hi' : Upper denom a z 0 (initial (digit (sample u b))) := by
      simpa only [Upper,coeff,offset,oddCount_zero,pow_zero,Nat.cast_one,Nat.cast_zero,
        one_mul,add_zero] using hi
    exact device hs denom_pos growth hz ho hf hw htab hn (by omega) hi' rfl
  obtain ⟨j,_,hj⟩ := hd
  rw [hdec] at hj
  exact hj.not_ge (hf j)

#print axioms row_pass
#print axioms device
#print axioms no_source
end Winding.Slope.Bounded
