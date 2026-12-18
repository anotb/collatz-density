module

public import Proof.LocalSweep

@[expose] public section

/-! Finite transported boundary for the existing scheduled profiles. -/
namespace Winding.Slope.Bounded
open History Shift

/-- Every shorter competing history pays at least the transported height. -/
def Strong120 (p q a : ℤ) (z : ℕ) : Prop :=
  ∀ i ≤ 120, ∀ y s : ℕ, y%3 ≠ 0 → s ≤ 16 → s ≤ i → size y s < size z i →
    shortcut^[s] y = shortcut^[i] z →
    a + p * (oddCount z i : ℤ) - q * (i : ℤ) ≤ score (hgt q) p q y s

variable {p q a : ℤ} {z B i y s L r f : ℕ} {Y U R : ℝ}

/-- Compare at a common endpoint before replacing the grid growth by three. -/
private theorem transport (hs : SmallDescent 48) (hq : 0 < q) (hf : High z)
    (hc : Strong120 p q a z) (hY : grid q a = 2 * Y) (hy : y%3 ≠ 0)
    (hD : s ≤ 16) (hlen : s ≤ i) (ht : oddCount y s ≤ oddCount z i)
    (hsize : size y s < size z i) (he : shortcut^[s] y = shortcut^[i] z) (hi : i ≤ 120) :
    grid q p ^ (oddCount z i - oddCount y s) * (2 * Y) ≤
      2^(i-s) * ((y : ℝ) - 3/2) := by
  have h := hc i hi y s hy hD hlen hsize he
  have hhi := high_before hs hy he (high_forward hf i)
  have hint : a + p * ((oddCount z i - oddCount y s : ℕ) : ℤ) ≤
      hgt q y + q * ((i - s : ℕ) : ℤ) := by
    rw [Int.natCast_sub ht, Int.natCast_sub hlen]
    unfold score at h
    linarith only [h]
  have hh := grid_mono hq hint
  rw [grid_mul, grid_pow, hY, grid_mul q (hgt q y), grid_pow, grid_q hq,
    mul_comm (2 * Y), mul_comm (grid q (hgt q y))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (height_spec (c := 3/2) le_rfl hq (hhi 0)).1 (by positivity))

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

private theorem price (hs : SmallDescent 48) (hq : 0 < q) (hf : High z)
    (hc : Strong120 p q a z) (hY : grid q a = 2 * Y) (hR : 3 < grid q p)
    (hD : L ≤ 16) (hz : z%2^L = r) {t : Trace} (hm : Match L r t)
    (hi : 2048 * ((z : ℝ) - 2 * Y) ≤ initial f) :
    2048 * weight L t ≤ 2 * (coeff r L * initial f + 2048 * offset r L) := by
  obtain ⟨y,hy,he,hp,hc',ht⟩ := lift_history (by omega) hz hm (hf L)
  have hlen := hm.1
  have h := transport hs hq hf hc hY hy (hlen.trans hD) hlen ht.le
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

def Common120 (z m : ℕ) : Prop :=
  decode m = z ∧
  (∀ L N, 8 ≤ L → L ≤ 24 → N ≤ 10 → Pass m L N) ∧
  ∀ L N F, 8 ≤ L → L ≤ 16 → N ≤ 10 → Valid L F → HistoryPass F m L N

private theorem common (hs : SmallDescent 48) (hq : 0 < q) (hf : High z)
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
  have bound := price hs hq hf hc hY hR hD hwi ha (initial_bound hdgt hd).2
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
theorem source (hs : SmallDescent 48) (hq : 0 < q) (hcap : Cap p q B)
    (hb : B ≤ 107) (hz : z%3 ≠ 0) (hf : High z) (ha : hgt q z < a)
    (hc : Strong120 p q a z) :
    ∃ b r : ℕ, 47 ≤ b ∧ b < B ∧ (r : ℤ) < q ∧ ((r : ℤ) - a) % q = 0 ∧
      ∀ u : ℕ, Mantissa q.toNat r u → Common120 z (sample u b) ∧
        2048 * ((z : ℝ) - grid q a) ≤ initial (digit (sample u b)) := by
  have hdom : OpenPath.Dominates (hgt q) p q 16 z 120 := by
    intro i hi y s hy hD hlen hsize he
    have h := hc i hi y s hy hD hlen hsize he
    unfold score at h ⊢
    omega
  have ho := OpenPath.selected_odd hq hz hf hdom
  let Y := grid q (a - q)
  have hY : grid q a = 2 * Y := by
    calc
      _ = grid q (q + (a - q)) := congrArg (grid q) (by omega)
      _ = _ := by rw [grid_mul,grid_q hq]
  have hfirst : (z : ℝ) - 3/2 < 2 * Y := by
    rw [← hY]
    exact (height_spec (c := 3/2) le_rfl hq (hf 0)).2.trans_le
      (grid_mono hq (Int.add_one_le_iff.mpr ha))
  have hp : ∀ j, 0 < j → j ≤ 120 → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3/2) := by
    intro j hj hjb
    have ht : oddCount (shortcut^[j] z) 0 ≤ oddCount z j := by simp
    have hsize : size (shortcut^[j] z) 0 < size z j := by
      rw [size, oddCount_zero, size]
      omega
    simpa only [oddCount_zero, Nat.sub_zero] using
      transport hs hq hf hc hY (unit_forward hz j) (Nat.zero_le _) (Nat.zero_le _) ht hsize rfl hjb
  obtain ⟨hl,hu,hR,he⟩ := bounds hq hcap (hf 0) ho hz (grid_pos q _) hfirst hp
  obtain ⟨b,hlo,hhi,r,hr,hrq,heq⟩ := dyadic_grid hq hl hu
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  refine ⟨b,r,hlo,hhi,hrq,grid_residue hq heq,?_⟩
  intro u hu
  rw [sample_eq u (by omega)]
  have hencl := point_encloses (show 0 < q.toNat by omega) hu (show b ≤ 106 by omega)
  rw [Int.toNat_of_nonneg hq.le, ← heq] at hencl
  refine ⟨common hs hq hf hc hY hR he hencl,?_⟩
  obtain ⟨_,hbyte,_,hd,_⟩ := rounded he hencl
  rw [hY]
  exact (initial_bound (by unfold digit; omega) hd).2

end Winding.Slope.Bounded
