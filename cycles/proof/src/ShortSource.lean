import ShortRows

/-!
# A prescribed upper boundary over a finite observed segment

The transported source and block estimates of BoundedSlope and BoundedBlock
only need competitors through date 120. FiniteWindow.Ground supplies the
floor at those competitors and at every possible shortcut clearance.
-/
namespace Winding.Slope.Short
open History Shift Local
open History.OpenPath.FiniteWindow (Ground Clears)
open Bounded (Strong120 Common120)

variable {p q a : ℤ} {z B i y s L r f : ℕ} {Y U R : ℝ}

/-- Compare at a common endpoint before replacing the grid growth by three. -/
private theorem transport (hq : 0 < q) (hf : Ground 120 z)
    (hc : Strong120 p q a z) (hY : grid q a = 2 * Y) (hy : y%3 ≠ 0)
    (hD : s ≤ 16) (hlen : s ≤ i) (ht : oddCount y s ≤ oddCount z i)
    (hsize : size y s < size z i) (he : shortcut^[s] y = shortcut^[i] z) (hi : i ≤ 120) :
    grid q p ^ (oddCount z i - oddCount y s) * (2 * Y) ≤
      2^(i-s) * ((y : ℝ) - 3/2) := by
  have h := hc i hi y s hy hD hlen hsize he
  have hhi := hf i hi y s hD hlen he
  have hint : a + p * ((oddCount z i - oddCount y s : ℕ) : ℤ) ≤
      hgt q y + q * ((i - s : ℕ) : ℤ) := by
    rw [Int.natCast_sub ht, Int.natCast_sub hlen]
    unfold score at h
    linarith only [h]
  have hh := grid_mono hq hint
  rw [grid_mul, grid_pow, hY, grid_mul q (hgt q y), grid_pow, grid_q hq,
    mul_comm (2 * Y), mul_comm (grid q (hgt q y))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (height_spec (c := 3/2) le_rfl hq hhi).1 (by positivity))

-- The private estimates in HistoryGrid only use these prefix inequalities.
private theorem first_step (ho : z % 2 = 1) :
    2 * (shortcut z : ℝ) = 3 * (z : ℝ) + 1 := by
  have h := shortcut_eq z
  rw [ho, pow_one] at h
  exact_mod_cast h

private theorem second_odd (ho : z % 2 = 1) (hR : 3 < R) (hy : 0 < Y)
    (hz : (z : ℝ) - 3 / 2 < 2 * Y)
    (h₂ : R ^ oddCount z 2 * (2 * Y) ≤ 2 ^ 2 * ((shortcut^[2] z : ℝ) - 3 / 2)) :
    z % 4 = 3 := by
  by_contra! hn
  have he : shortcut z % 2 = 0 := by
    unfold shortcut
    rw [ho, ite_eq_right (by decide)]
    omega
  have hstep := shortcut_eq (shortcut z)
  rw [he, pow_zero, one_mul, add_zero] at hstep
  have hr : 2 * (shortcut (shortcut z) : ℝ) = shortcut z := by exact_mod_cast hstep
  have hc : oddCount z 2 = 1 := by
    rw [show 2 = 1 + 1 by rfl, oddCount_succ, oddCount_one, Function.iterate_one, ho, he]
  rw [hc, pow_one, Function.iterate_succ_apply', Function.iterate_one] at h₂
  have hh := mul_lt_mul_of_pos_right hR (by positivity : 0 < 2 * Y)
  linarith only [first_step ho, hr, hz, h₂, hh]

private theorem all_virtual (ho : z % 2 = 1) (hR : 3 < R) (hy : 0 < Y)
    (hp : ∀ j : ℕ, 0 < j → j ≤ 120 → R ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3 / 2)) : Survives z Y 120 := by
  intro j hj hjb
  have hc : 0 < oddCount z j := by
    have he := oddCount_add z 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega, oddCount_one, ho] at he
    omega
  have hpow : (coeff z j : ℝ) < R ^ oddCount z j := by
    unfold coeff
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_left₀ hR (by norm_num) hc.ne'
  have h' := (mul_lt_mul_of_pos_right hpow (by positivity : 0 < 2 * Y)).trans_le (hp j hj hjb)
  have he : (2 : ℝ) ^ j * shortcut^[j] z = (coeff z j : ℝ) * z + offset z j := by
    unfold coeff
    exact_mod_cast affine z j
  linarith only [h', he]

private theorem bounds (hq : 0 < q) (hcap : Cap p q B)
    (hf : 2 ^ 48 ≤ z) (ho : z % 2 = 1) (hm : z % 3 ≠ 0)
    (hy : 0 < Y) (hz : (z : ℝ) - 3 / 2 < 2 * Y)
    (hp : ∀ j : ℕ, 0 < j → j ≤ 120 → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3 / 2)) :
    2 ^ 47 < Y ∧ Y < 2 ^ B ∧ 3 < grid q p ∧ Eligible z Y 120 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold Cap at hcap
  have hd : 0 < excess p q := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (q : ℝ)).trans hcap) (by positivity)
  have hg := grid_growth p hq
  have hR : 3 < grid q p := by linarith only [hg, div_pos hd hqr]
  have hodd := second_odd ho hR hy hz (hp 2 (by decide) (by decide))
  have hf' : (2 : ℝ) ^ 48 + 3 ≤ z := by
    exact_mod_cast (show 2 ^ 48 + 3 ≤ z by omega)
  have h₁ := hp 1 (by decide) (by decide)
  rw [oddCount_one, ho, pow_one, pow_one, Function.iterate_one] at h₁
  have he := first_step ho
  have hcost : (grid q p - 3) * Y < 5 / 4 := by linarith only [hz, h₁, he]
  have hdelta : delta z Y < 5 / 12 := by
    unfold delta
    linarith only [h₁, he, mul_lt_mul_of_pos_right hR hy]
  have hb : 12 * Y * (excess p q / q) < 5 := by
    linarith only [hcost, mul_le_mul_of_nonneg_right hg hy.le]
  rw [← mul_div_assoc, div_lt_iff₀ hqr] at hb
  refine ⟨by linarith only [hz, hf'], ?_, hR,
    ⟨hodd, hm, by unfold delta; linarith only [hz], hdelta, all_virtual ho hR hy hp⟩⟩
  by_contra! h
  exact (hb.trans hcap).not_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) hd.le)

private theorem price (hq : 0 < q) (hf : Ground 120 z)
    (hc : Strong120 p q a z) (hY : grid q a = 2 * Y) (hR : 3 < grid q p)
    (hD : L ≤ 16) (hz : z%2^L = r) {t : Trace} (hm : Match L r t)
    (hi : 2048 * ((z : ℝ) - 2 * Y) ≤ initial f) :
    2048 * weight L t ≤ 2 * (coeff r L * initial f + 2048 * offset r L) := by
  obtain ⟨y,hy,he,hp,hc',ht⟩ := lift_history (by omega) hz hm (hf.high L (by omega))
  have hlen := hm.1
  have h := transport hq hf hc hY hy (hlen.trans hD) hlen ht.le
    (by unfold size; omega) he (by omega)
  have hpos : 0 ≤ 2 * Y := by rw [← hY]; exact (grid_pos _ _).le
  have hb := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hR.le (oddCount z L - oddCount y t.len)) hpos).trans h
  have hsplit : (coeff z L : ℝ) =
      (coeff y t.len : ℝ) * (3 : ℝ)^(oddCount z L - oddCount y t.len) := by
    unfold coeff
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le ht.le]
  have hprice : (coeff z L : ℝ) * (2 * Y) ≤
      2^(L-t.len) * ((coeff y t.len : ℝ) * ((y : ℝ)-3/2)) := by
    rw [hsplit, mul_assoc, mul_left_comm ((2 : ℝ)^(L-t.len))]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  obtain ⟨hzp,hzc,_⟩ := low_word hz
  rw [hzp,hp] at hprice
  have hnat : coeff r L * z + offset r L =
      2^(L-t.len) * (coeff t.bits t.len * y + offset t.bits t.len) := by
    rw [← hzp, ← hzc, ← hp, ← hc']
    unfold coeff
    rw [← affine, ← affine, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen]
  have ha : (coeff r L : ℝ) * z + offset r L =
      2^(L-t.len) * ((coeff t.bits t.len : ℝ) * y + offset t.bits t.len) := by
    exact_mod_cast hnat
  have hw : 2048 * (weight L t : ℝ) ≤
      2 * ((coeff r L : ℝ) * initial f + 2048 * offset r L) := by
    unfold weight
    push_cast
    linarith only [ha,hprice,
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (coeff r L))]
  exact_mod_cast hw

private theorem common (hq : 0 < q) (hf : Ground 120 z)
    (hc : Strong120 p q a z) (hY : grid q a = 2 * Y) (hR : 3 < grid q p)
    (he : Eligible z Y 120) (hU : Encloses Y U) : Common120 z (scaled U) := by
  obtain ⟨_,hbyte,hz,hd,_⟩ := rounded he hU
  have passes : ∀ L N, 8 ≤ L → L ≤ 24 → N ≤ 10 → Pass (scaled U) L N := by
    intro L N hL hL' hn
    exact (pass_of_eligible he hU hL
      (by omega) hn (by omega)).2
  refine ⟨hz,passes,?_⟩
  intro L N F hL hD hn hv
  obtain ⟨hm,hb,ho,hz3,hk⟩ := passes L N hL (by omega) hn
  refine ⟨hm,hb,?_,hz3,hk⟩
  let i := address (scaled U) L
  have hi : i < 2^(L-2) := Nat.mod_lt _ (by positivity)
  rcases hv i hi with h | ⟨t,ha,ht⟩
  · exact ho.trans_le h
  by_contra! hbad
  have hwi : z % 2^L = 4*i+3 := by
    rw [← hz,decode,first_index _ _ (by omega)]
    rfl
  have hdgt : digit (scaled U) ≤ 53 := by unfold digit; omega
  have bound := price hq hf hc hY hR hD hwi ha (initial_bound hdgt hd).2
  have hcredit : initial (digit (scaled U)) ≤ initial (F i) := by
    change F i ≤ digit (scaled U) at hbad
    unfold initial
    omega
  exact ht.not_ge (bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hcredit) _)))

private theorem grid_residue {b : ℕ} (hq : 0 < q)
    (he : grid q (a - q) = 2 ^ b * grid q r) : ((r : ℤ) - a) % q = 0 := by
  have hmono : StrictMono (grid q) := by
    intro i j hij
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
  have h : a - q = q * (b : ℤ) + r := by
    apply hmono.injective
    rw [grid_mul, grid_pow, grid_q hq, he]
  exact Int.emod_eq_zero_of_dvd ⟨-(b : ℤ) - 1, by linarith only [h]⟩

/-- A single residue and octave work simultaneously for every admissible
mantissa and every supported conventional or history scan. -/
theorem source (hq : 0 < q) (hcap : Cap p q B)
    (hb : B ≤ 107) (hz : z%3 ≠ 0) (hf : Ground 120 z) (ha : hgt q z < a)
    (hc : Strong120 p q a z) :
    ∃ b r : ℕ, 47 ≤ b ∧ b < B ∧ (r : ℤ) < q ∧ ((r : ℤ) - a) % q = 0 ∧
      ∀ u : ℕ, Mantissa q.toNat r u → Common120 z (sample u b) ∧
        2048 * ((z : ℝ) - grid q a) ≤ initial (digit (sample u b)) := by
  have hdom : OpenPath.Dominates (hgt q) p q 16 z 120 := by
    intro i hi y s hy hD hlen hsize he
    have h := hc i hi y s hy hD hlen hsize he
    unfold score at h ⊢
    omega
  have ho := OpenPath.FiniteWindow.selected_odd hq hz hf hdom
  let Y := grid q (a - q)
  have hY : grid q a = 2 * Y := by
    calc
      _ = grid q (q + (a - q)) := congrArg (grid q) (by omega)
      _ = _ := by rw [grid_mul,grid_q hq]
  have hfirst : (z : ℝ) - 3/2 < 2 * Y := by
    rw [← hY]
    exact (height_spec (c := 3/2) le_rfl hq (hf.high 0 (by decide))).2.trans_le
      (grid_mono hq (Int.add_one_le_iff.mpr ha))
  have hp : ∀ j, 0 < j → j ≤ 120 → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3/2) := by
    intro j hj hjb
    have ht : oddCount (shortcut^[j] z) 0 ≤ oddCount z j := by simp
    have hsize : size (shortcut^[j] z) 0 < size z j := by
      rw [size, oddCount_zero, size]
      omega
    simpa only [oddCount_zero, Nat.sub_zero] using
      transport hq hf hc hY (unit_forward hz j) (Nat.zero_le _) (Nat.zero_le _) ht hsize rfl hjb
  obtain ⟨hl,hu,hR,he⟩ := bounds hq hcap (hf.high 0 (by decide)) ho hz (grid_pos q _) hfirst hp
  obtain ⟨b,hlo,hhi,r,hr,hrq,heq⟩ := dyadic_grid hq hl hu
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  refine ⟨b,r,hlo,hhi,hrq,grid_residue hq heq,?_⟩
  intro u hu
  rw [sample_eq u (by omega)]
  have hencl := point_encloses (show 0 < q.toNat by omega) hu (show b ≤ 106 by omega)
  rw [Int.toNat_of_nonneg hq.le, ← heq] at hencl
  refine ⟨common hq hf hc hY hR he hencl,?_⟩
  obtain ⟨_,hbyte,_,hd,_⟩ := rounded he hencl
  rw [hY]
  exact (initial_bound (by unfold digit; omega) hd).2

variable {j w N d D : ℕ} {F T : Table}

/-- Strictness comes from the positive difference in the two odd counts. -/
private theorem endpoint (hq : 0 < q) (hR : 3 < grid q p)
    (hf : Ground 120 z) (hc : Strong120 p q a z) (hy : y%3 ≠ 0)
    (hD : s ≤ 16) (hlen : s ≤ i) (ht : oddCount y s < oddCount z i)
    (he : shortcut^[s] y = shortcut^[i] z) (hi : i ≤ 120) :
    2^(i-s) * (2 * (offset y s : ℝ) + 3 * coeff y s) <
      2 * ((coeff z i : ℝ) * ((z : ℝ) - grid q a) + offset z i) := by
  have h := hc i hi y s hy hD hlen (by unfold size; omega) he
  have hhi := hf i hi y s hD hlen he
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
      (height_spec (c := 3/2) le_rfl hq hhi).1 (by positivity))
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

private theorem lift (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : Ground 120 z)
    (hj : 0 < j) (hj' : j ≤ 12) (hwin : i+12 ≤ 120) {t : Trace}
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
  have hjoin : 2^48 ≤ shortcut^[j] (shortcut^[i] z) := by
    rw [← Function.iterate_add_apply]
    exact hf.high _ (by omega)
  obtain ⟨y,hy,he,hp,hd,ht⟩ := lift_history (by omega) rfl h hjoin
  refine ⟨h.1,y,hy,?_,hp,hd,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact he
  rw [oddCount_add]
  omega

theorem row_pass (hq : 0 < q) (hR : 3 < grid q p)
    (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : Ground 120 z) (hc : Strong120 p q a z)
    (hu : Upper q a z i w) (hwin : i+12 ≤ 120) {v : ℕ} (hv : LocalRow (shortcut^[i] z % 4096) v) :
    v ≤ w := by
  obtain ⟨j,hj,hj',t,hm,ht⟩ := hv
  have hdvd : 2^j ∣ (4096:ℕ) := pow_dvd_pow 2 hj'
  rw [Nat.mod_mod_of_dvd _ hdvd] at hm
  obtain ⟨hlen,y,hy,he,hp,hd,hcount⟩ := lift hz ho hf hj hj' hwin hm
  have hh := endpoint hq hR hf hc hy (by omega) (by omega) hcount he (by omega)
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

theorem device (hq : 0 < q) (hR : 3 < grid q p)
    (hz : z%3 ≠ 0) (ho : z%2 = 1) (hf : Ground 120 z) (hc : Strong120 p q a z)
    (hv : LocalValid T) (hn : N ≤ 10) (hwin : i+12*N ≤ 120) (hu : Upper q a z i w)
    (hd : d % 2^(12*N) = (shortcut^[i] z) % 2^(12*N)) :
    LocalKeep T d w N := by
  induction N generalizing i d w with
  | zero => trivial
  | succ N ih =>
    have hl := same_low hd
    refine ⟨?_, Or.inr ?_⟩
    · rw [hl]
      exact row_pass hq hR hz ho hf hc hu (by omega) (hv _ (Nat.mod_lt _ (by decide))).2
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

theorem no_source (hD : 120 ≤ D) (hv : Valid 16 F) (htab : LocalValid T)
    (hg : RowsWithin D F T N) (hz : z%3 ≠ 0) (hf : Ground D z) (ha : hgt denom z < a)
    (hw : Strong120 slope denom a z)
    (hrw : ∀ r : ℕ, (r:ℤ) < denom → ((r:ℤ)-a)%denom = 0 → ∃ t < N, row t = r) :
    False := by
  have hf' : Ground 120 z := fun t ht => hf t (ht.trans hD)
  obtain ⟨b,r,hb,hb',hr,hm,hu⟩ :=
    source denom_pos height_cap (by decide) hz hf' ha hw
  obtain ⟨t,ht,he⟩ := hrw r hr hm
  obtain ⟨u,_,hm',hc⟩ := hg t ht
  rw [he] at hm'
  obtain ⟨⟨hdec,old,new⟩,hi⟩ := hu u hm'
  have hd : Clears D (sample u b) := by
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
    exact device denom_pos growth hz ho hf' hw htab hn (by omega) hi' rfl
  obtain ⟨j,hj',hj⟩ := hd
  rw [hdec] at hj
  exact hj.not_ge (hf.high j hj')

#print axioms source
#print axioms row_pass
#print axioms device
#print axioms no_source
end Winding.Slope.Short
