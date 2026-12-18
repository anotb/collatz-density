import OpenPotential

/-!
# A finite return for a high observed segment

Only the first T shortcut steps are observed, for a clearance horizon T ≥ 120. The 16-step incoming
histories of the initial point and all shorter competitors are bounded
directly by the affine identity. The crossing and preview estimates below
specialize OpenGrid, OpenCost and OpenReturn to this finite information.
-/

namespace Winding.History.OpenPath.FiniteWindow
open Shift Real

variable {w z y d s i T : ℕ}

/-- A path of at most 16 steps can grow by a factor of at most 1024
in the shifted variable x+1. -/
theorem incoming (hd : d ≤ 16) (he : shortcut^[d] y = w) (hw : 2^58 ≤ w) :
    2^48 ≤ y := by
  have htab : ∀ j : Fin 17, (3 : ℕ)^j.val ≤ 1024 * 2^j.val := by decide +kernel
  have hr : 3^d ≤ 1024 * 2^d := htab ⟨d,by omega⟩
  obtain ⟨hp, hc⟩ := word_bounds y d
  have ht : 2^d * w = coeff y d * y + offset y d := by
    rw [← he]
    exact affine y d
  have hi : 2^d * (w + 1) ≤ 2^d * (1024 * (y + 1)) := by
    calc
      _ = coeff y d * y + (offset y d + 2^d) := by rw [Nat.mul_add, ht, mul_one, add_assoc]
      _ ≤ 3^d * y + 3^d := Nat.add_le_add (Nat.mul_le_mul_right _ hp) hc
      _ = 3^d * (y + 1) := by rw [Nat.mul_add, mul_one]
      _ ≤ (1024 * 2^d) * (y + 1) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left hi (by positivity)
  omega

/-- All competitors joining the chosen path in the observed window start
above the 48-bit floor. Zero-step competitors include the path itself. -/
def Ground (T z : ℕ) : Prop :=
  ∀ i ≤ T, ∀ y s, s ≤ 16 → s ≤ i → shortcut^[s] y = shortcut^[i] z → 2^48 ≤ y

theorem Ground.high (hf : Ground T z) (i : ℕ) (hi : i ≤ T) :
    2^48 ≤ shortcut^[i] z :=
  hf i hi _ 0 (by decide) (Nat.zero_le _) rfl

/-- Before the join date d, complete the competing path with the shared
suffix. After d, its target is on the observed forward segment. -/
theorem ground_of_path (hp : Path 16 w z d)
    (hf : ∀ j ≤ T, 2^58 ≤ shortcut^[j] w) : Ground T z := by
  intro i hi y s hs hsi he
  obtain ⟨_,hd,hw⟩ := hp
  by_cases h : i ≤ d
  · have hj : shortcut^[d - i + s] y = w := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hw]
    exact incoming (by omega) hj (hf 0 (Nat.zero_le _))
  · have hj : shortcut^[s] y = shortcut^[i - d] w := by
      rw [he, ← hw, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact incoming hs hj (hf (i - d) (by omega))

/-! ## Finite grid witness -/

structure LocalWitness (p q : ℤ) (z : ℕ) (Y : ℝ) : Prop where
  ground : Ground 120 z
  dominant : Dominates (hgt q) p q 16 z 120
  boundary : grid q (hgt q z + 1) = 2 * Y
  rate : 3 < grid q p
  eligible : Eligible z Y 120

variable {B₀ : ℕ} {p q : ℤ} {Y R : ℝ}

theorem selected_odd (hq : 0 < q) (hz : z%3 ≠ 0) (hf : Ground 120 z)
    (hc : Dominates (hgt q) p q 16 z 120) : z%2 = 1 := by
  by_contra! hn
  have he : z%2 = 0 := by omega
  let t := shortcut z
  have ht : z = 2*t := by unfold t; rw [shortcut,ite_eq_left he]; omega
  have hhi : 2^48 ≤ t := hf.high 1 (by decide)
  have h₁ := strict_prefix hz hc 1 (by decide) (by decide)
  rw [oddCount_one, he, Nat.cast_zero, mul_zero, Function.iterate_one,
    Nat.cast_one, mul_one] at h₁
  change hgt q z + 1 + 0 ≤ hgt q t + q at h₁
  have h₂ : hgt q t + q ≤ hgt q z := ht ▸
    (height_half (c := 3/2) (by norm_num) le_rfl hq t hhi)
  omega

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
  intro j hj hj'
  have hc : 0 < oddCount z j := by
    have he := oddCount_add z 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega, oddCount_one, ho] at he
    omega
  have hpow : (coeff z j : ℝ) < R ^ oddCount z j := by
    unfold coeff
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_left₀ hR (by norm_num) hc.ne'
  have h' := (mul_lt_mul_of_pos_right hpow (by positivity : 0 < 2 * Y)).trans_le (hp j hj hj')
  have he : (2 : ℝ) ^ j * shortcut^[j] z = (coeff z j : ℝ) * z + offset z j := by
    unfold coeff
    exact_mod_cast affine z j
  linarith only [h', he]

private theorem bounds (hq : 0 < q) (hcap : Cap p q B₀)
    (hf : 2 ^ 48 ≤ z) (ho : z % 2 = 1) (hm : z % 3 ≠ 0)
    (hy : 0 < Y) (hz : (z : ℝ) - 3 / 2 < 2 * Y)
    (hp : ∀ j : ℕ, 0 < j → j ≤ 120 → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3 / 2)) :
    2 ^ 47 < Y ∧ Y < 2 ^ B₀ ∧ Eligible z Y 120 := by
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
  refine ⟨by linarith only [hz, hf'], ?_,
    ⟨hodd, hm, by unfold delta; linarith only [hz], hdelta, all_virtual ho hR hy hp⟩⟩
  by_contra! h
  exact (hb.trans hcap).not_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) hd.le)

theorem witness (hq : 0 < q) (hcap : Cap p q B₀) (hz : z%3 ≠ 0)
    (hf : Ground 120 z) (hc : Dominates (hgt q) p q 16 z 120) :
    ∃ b r : ℕ, 47 ≤ b ∧ b < B₀ ∧ (r : ℤ) < q ∧
      LocalWitness p q z (2^b * grid q r) := by
  have hodd := selected_odd hq hz hf hc
  let Y := grid q (hgt q z + 1 - q)
  have hy : 0 < Y := grid_pos q _
  have hY : grid q (hgt q z + 1) = 2 * Y := by
    calc
      _ = grid q (q + (hgt q z + 1 - q)) := congrArg (grid q) (by omega)
      _ = _ := by rw [grid_mul,grid_q hq]
  have hfirst : (z : ℝ) - 3/2 < 2 * Y := by
    rw [← hY]
    exact (height_spec (c := 3/2) le_rfl hq (hf.high 0 (by decide))).2
  have hp : ∀ j, 0 < j → j ≤ 120 → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3/2) := by
    intro j hj ht
    have hh := grid_mono hq (strict_prefix hz hc j hj ht)
    rw [grid_mul, grid_pow, hY, grid_mul q (hgt q (shortcut^[j] z)),
      grid_pow, grid_q hq, mul_comm, mul_comm (grid q (hgt q (shortcut^[j] z)))] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (height_spec (c := 3/2) le_rfl hq (hf.high j (by omega))).1 (by positivity))
  obtain ⟨hl,hu,he⟩ := bounds hq hcap (hf.high 0 (by decide)) hodd hz hy hfirst hp
  obtain ⟨b,hb,hB,r,hr,hrq,heq⟩ := dyadic_grid hq hl hu
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  unfold Y at hY he
  rw [heq] at hY he
  refine ⟨b,r,hb,hB,hrq,hf,hc,hY,?_,he⟩
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold Cap at hcap
  have hd : 0 < excess p q := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (q : ℝ)).trans hcap) (by positivity)
  linarith only [grid_growth p hq, div_pos hd hqr]

/-! ## Finite preview competitors -/

variable {L r f : ℕ} {a : Trace}

theorem transported (hq : 0 < q)
    (W : LocalWitness p q z Y) (hD : L ≤ 16) (hB : L ≤ 120) (hy : y%3 ≠ 0)
    (hlen : s ≤ L) (ht : oddCount y s < oddCount z L)
    (he : shortcut^[s] y = shortcut^[L] z) :
    (coeff z L : ℝ) * (2 * Y) ≤
      2^(L-s) * ((coeff y s : ℝ) * ((y : ℝ)-3/2)) := by
  have hsize : size y s < size z L := by unfold size; omega
  have h := W.dominant L hB y s hy (hlen.trans hD) hlen hsize he
  have hhi := W.ground L (by omega) y s (hlen.trans hD) hlen he
  have hint : hgt q z + 1 + p * ((oddCount z L - oddCount y s : ℕ) : ℤ) ≤
      hgt q y + q * ((L - s : ℕ) : ℤ) := by
    rw [Int.natCast_sub ht.le, Int.natCast_sub hlen]
    unfold score at h
    linarith only [Int.add_one_le_iff.mpr h]
  have hh := grid_mono hq hint
  rw [grid_mul, grid_pow, W.boundary, grid_mul q (hgt q y), grid_pow, grid_q hq,
    mul_comm (2 * Y), mul_comm (grid q (hgt q y))] at hh
  have hY : 0 ≤ 2 * Y := by rw [← W.boundary]; exact (grid_pos _ _).le
  have hlow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) W.rate.le (oddCount z L - oddCount y s)) hY
  have hb : (3 : ℝ)^(oddCount z L - oddCount y s) * (2 * Y) ≤
      2^(L-s) * ((y : ℝ)-3/2) :=
    (hlow.trans hh).trans (mul_le_mul_of_nonneg_left
      (height_spec (c := 3/2) le_rfl hq hhi).1 (by positivity))
  have hsplit : (coeff z L : ℝ) =
      (coeff y s : ℝ) * (3 : ℝ)^(oddCount z L - oddCount y s) := by
    unfold coeff
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le ht.le]
  rw [hsplit, mul_assoc, mul_left_comm ((2 : ℝ)^(L-s))]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem real_price (hq : 0 < q) (W : LocalWitness p q z Y)
    (hD : L ≤ 16) (hL : L ≤ 24) (hz : z%2^L = r) (hm : Match L r a) :
    (weight L a : ℝ) ≤ 2 * ((coeff r L : ℝ) * ((z : ℝ) - 2 * Y) + offset r L) := by
  obtain ⟨y,hy,he,hp,hc,ht⟩ := lift_history hL hz hm (W.ground.high L (by omega))
  have hprice := transported hq W hD (by omega) hy hm.1 ht he
  obtain ⟨hzp,hzc,_⟩ := low_word hz
  rw [hzp,hp] at hprice
  have hnat : coeff r L * z + offset r L =
      2^(L-a.len) * (coeff a.bits a.len * y + offset a.bits a.len) := by
    rw [← hzp, ← hzc, ← hp, ← hc]
    unfold coeff
    rw [← affine, ← affine, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm.1]
  have ha : (coeff r L : ℝ) * z + offset r L =
      2^(L-a.len) * ((coeff a.bits a.len : ℝ) * y + offset a.bits a.len) := by
    exact_mod_cast hnat
  unfold weight
  push_cast
  linarith only [ha,hprice]

/-- Every valid certificate gives a necessary lower bound on the
rounded starting credit. This is the complete arithmetic filter. -/
theorem integer_price (hq : 0 < q) (W : LocalWitness p q z Y)
    (hD : L ≤ 16) (hL : L ≤ 24) (hz : z%2^L = r) (hm : Match L r a)
    (hi : 2048 * ((z : ℝ) - 2 * Y) ≤ initial f) :
    2048 * weight L a ≤ 2 * (coeff r L * initial f + 2048 * offset r L) := by
  have h : 2048 * (weight L a : ℝ) ≤
      2 * ((coeff r L : ℝ) * initial f + 2048 * offset r L) := by
    linarith only [real_price hq W hD hL hz hm,
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (coeff r L))]
  exact_mod_cast h

/-! ## Mixed scan -/

variable {N : ℕ} {U : ℝ} {F : Table}

theorem history_pass (hq : 0 < q) (W : LocalWitness p q z Y)
    (hU : Encloses Y U) (hD : L ≤ 16) (hL : 8 ≤ L) (hL' : L ≤ 24)
    (hn : N ≤ 10) (hv : Valid L F) :
    HistoryPass F (scaled U) L N := by
  obtain ⟨hz,hm,hb,ho,hz3,hk⟩ := pass_of_eligible
    W.eligible hU hL (by omega) hn (by omega)
  refine ⟨hm,hb,?_,hz3,hk⟩
  let i := address (scaled U) L
  have hi : i < 2^(L-2) := Nat.mod_lt _ (by positivity)
  rcases hv i hi with h | ⟨a,ha,ht⟩
  · exact ho.trans_le h
  by_contra! hf
  have hwi : z % 2^L = 4*i+3 := by
    rw [← hz,decode,first_index _ _ (by omega)]
    rfl
  obtain ⟨_,hbyte,_,hd,_⟩ := rounded W.eligible hU
  have hdgt : digit (scaled U) ≤ 53 := by unfold digit; omega
  have bound := integer_price hq W hD hL' hwi ha (initial_bound hdgt hd).2
  have hcredit : initial (digit (scaled U)) ≤ initial (F i) := by
    change F i ≤ digit (scaled U) at hf
    unfold initial
    omega
  exact ht.not_ge (bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hcredit) _)))

/-- A deadline for the direct descent check on a surviving cell. -/
def Clears (T m : ℕ) : Prop :=
  ∃ t ≤ T, shortcut^[t] (decode m) < 2^48

/-- Identical grid and profile choices to History.Mixed, with an explicit
deadline for a descent from the original decoded input. -/
def MixedWithin (T B₀ Q₀ : ℕ) (F : Table) : Prop :=
  ∀ r < Q₀, ∃ u < 2^128, Mantissa Q₀ r u ∧
    ∀ b, 47 ≤ b → b < B₀ →
      (∃ L N, 12 ≤ L ∧ L ≤ 24 ∧ 2 ≤ N ∧ N ≤ 10 ∧
        (Pass (sample u b) L N → Clears T (sample u b))) ∨
      (∃ N, 2 ≤ N ∧ N ≤ 10 ∧
        (HistoryPass F (sample u b) 16 N → Clears T (sample u b)))

theorem mixed_iff (B₀ Q₀ : ℕ) (F : Table) :
    MixedWithin 100000 B₀ Q₀ F ↔ Mixed B₀ Q₀ F := Iff.rfl

def FastMixed : Prop := MixedWithin 4096 97 Q Eval.head.get

theorem no_dominance {B₀ Q₀ : ℕ} (hT : 120 ≤ T) (hq : 0 < Q₀)
    (hcap : Cap p Q₀ B₀) (hb : B₀ ≤ 107) (hv : Valid 16 F) (hm : MixedWithin T B₀ Q₀ F)
    (hz : z%3 ≠ 0) (hf : Ground T z) (hc : Dominates (hgt Q₀) p Q₀ 16 z 120) : False := by
  have hq' : 0 < (Q₀ : ℤ) := by exact_mod_cast hq
  obtain ⟨b,r,hl,hu,hr,W⟩ := witness hq' hcap hz (fun j hj => hf j (hj.trans hT)) hc
  obtain ⟨u,_,hnum,scan⟩ := hm r (by exact_mod_cast hr)
  have hen := point_encloses hq hnum (show b ≤ 106 by omega)
  have he := (rounded W.eligible hen).2.2.1
  have hclear : Clears T (scaled (point u b)) := by
    have hcell := scan b hl hu
    rw [sample_eq u (by omega)] at hcell
    rcases hcell with ⟨L,N,hL,hL',_,hn,ha⟩ | ⟨N,_,hn,ha⟩
    · exact ha (pass_of_eligible W.eligible hen (by omega) (by omega) hn (by omega)).2
    · exact ha (history_pass hq' W hen le_rfl (by decide) (by decide) hn hv)
  obtain ⟨t,htime,ht⟩ := hclear
  rw [he] at ht
  exact ht.not_ge (hf.high t htime)

/-- An optimal incoming path of length d leaves 120-d observed steps
available for the return. -/
theorem recross_by_history (hT : 120 ≤ T) (hv : Valid 16 F) (hm : MixedWithin T 97 Q F)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ T, 2^58 ≤ shortcut^[i] w)
    (ho : Optimal (hgt Q) P Q 16 w z d) :
    ∃ j : ℕ, 1 ≤ j ∧ d+j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j := by
  by_contra! h
  apply no_dominance hT (by decide) cap97 (by decide) hv hm ho.1.1 (ground_of_path ho.1 hf)
  apply selected hw ho
  intro j hj hj'
  exact h j hj hj'

theorem recross (hT : 120 ≤ T) (hv : Valid 16 F) (hm : MixedWithin T 97 Q F)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ T, 2^58 ≤ shortcut^[i] w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j := by
  obtain ⟨z,d,ho,_⟩ := best_spec (hgt Q) P Q 16 hw
  obtain ⟨j,hj,hj',he⟩ := recross_by_history hT hv hm hw hf ho
  exact ⟨j,hj,by omega,he⟩

theorem certified58 (hm : Mixed 97 Q Eval.head.get)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ 100000, 2^58 ≤ shortcut^[i] w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  recross (T := 100000) (by decide) Eval.head_valid hm hw hf

theorem certified (hm : Mixed 97 Q Eval.head.get)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ 100000, 2^60 ≤ shortcut^[i] w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  certified58 hm hw (fun i hi => (by decide : 2^58 ≤ (2:ℕ)^60).trans (hf i hi))

theorem certified4096 (hm : FastMixed)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ 4096, 2^60 ≤ shortcut^[i] w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  recross (T := 4096) (by decide) Eval.head_valid hm hw
    (fun i hi => (by decide : 2^58 ≤ (2:ℕ)^60).trans (hf i hi))

/-! ## The endpoint needs only a pointwise bound -/

private theorem word_loss (y : ℕ) (hd : d ≤ 16) :
    2*offset y d + 3*coeff y d ≤ 3284*2^d := by
  have hh : ∀ n : Fin 17, 5*3^n.val ≤ (3286:ℕ)*2^n.val := by decide +kernel
  have hp : 5*3^d ≤ 3286*2^d := hh ⟨d,by omega⟩
  obtain ⟨ha,hb⟩ := word_bounds y d
  omega

private theorem log_loss (hp : Path 16 w y d) (hf : 2^48 ≤ w) :
    log ((w:ℝ)-1642) + d * log 2 ≤
      oddCount y d * log 3 + log ((y:ℝ)-3/2) := by
  have hw : 0 < (w:ℝ)-1642 := by linarith only [floor_real hf]
  have ht : (2:ℝ)^d * w = (3:ℝ)^oddCount y d * y + offset y d := by
    rw [← hp.2.2]
    exact_mod_cast affine y d
  have hc : (2:ℝ)*offset y d + 3*3^oddCount y d ≤ 3284*2^d := by
    have h := word_loss y hp.2.1
    unfold coeff at h
    exact_mod_cast h
  have h : (2:ℝ)^d * ((w:ℝ)-1642) ≤ 3^oddCount y d * ((y:ℝ)-3/2) := by
    linarith only [ht,hc]
  have hy : 0 < (y:ℝ)-3/2 :=
    pos_of_mul_pos_right ((by positivity : 0 < (2:ℝ)^d * ((w:ℝ)-1642)).trans_le h)
      (by positivity)
  have a := log_le_log (by positivity) h
  rw [log_mul (by positivity) hw.ne',log_mul (by positivity) hy.ne',log_pow,log_pow] at a
  linarith only [a]

theorem best_lower58 (hw : w%3 ≠ 0) (hf : 2^58 ≤ w) :
    log ((w:ℝ)-1642) < ell * ((B w:ℝ) + 1) := by
  obtain ⟨y,d,ho,hb⟩ := best_spec (hgt Q) P Q 16 hw
  have hfy : 2^48 ≤ y := incoming ho.1.2.1 ho.1.2.2 hf
  have he : (B w:ℝ) = (hgt Q y:ℝ) + (P:ℝ) * oddCount y d - Q * (d:ℝ) := by
    change B w = hgt Q y + P * oddCount y d - Q * (d:ℤ) at hb
    exact_mod_cast hb
  have he₁ : log 3 ≤ (P:ℝ) * ell := sub_nonneg.mp eta_pos.le
  rw [he]
  calc
    _ ≤ oddCount y d * log 3 + log ((y:ℝ)-3/2) - d * log 2 :=
      (le_sub_iff_add_le).mpr (log_loss ho.1 ((by decide : 2^48 ≤ (2:ℕ)^58).trans hf))
    _ < oddCount y d * ((P:ℝ)*ell) + ell * ((hgt Q y:ℝ)+1) - d * log 2 :=
      sub_lt_sub_right (add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)) (height_bounds hfy).2) _
    _ = _ := by rw [← ell_mul]; ring

theorem potential_lower58 (hw : w%3 ≠ 0) (hf : 2^58 ≤ w) :
    -potential w < 1650/(w:ℝ) := by
  have hF : (2:ℝ)^48 ≤ w := floor_real ((by decide : 2^48 ≤ (2:ℕ)^58).trans hf)
  have hw' : (0:ℝ) < w := by linarith only [hF]
  have hs' : 0 < (w:ℝ)-1642 := by linarith only [hF]
  calc
    _ < log w - log ((w:ℝ)-1642) := by
      unfold potential
      linarith only [best_lower58 hw hf]
    _ = log ((w:ℝ)/((w:ℝ)-1642)) := (log_div hw'.ne' hs'.ne').symm
    _ ≤ (w:ℝ)/((w:ℝ)-1642)-1 := log_le_sub_one_of_pos (by positivity)
    _ = 1642/((w:ℝ)-1642) := by field_simp; ring
    _ < 1650/(w:ℝ) := by
      rw [div_lt_div_iff₀ hs' hw']
      linarith only [hF]

theorem best_lower (hw : w%3 ≠ 0) (hf : 2^60 ≤ w) :
    log ((w:ℝ)-1642) < ell * ((B w:ℝ)+1) :=
  best_lower58 hw ((by decide : 2^58 ≤ (2:ℕ)^60).trans hf)

theorem potential_lower (hw : w%3 ≠ 0) (hf : 2^60 ≤ w) :
    -potential w < 1650/(w:ℝ) :=
  potential_lower58 hw ((by decide : 2^58 ≤ (2:ℕ)^60).trans hf)

#print axioms incoming
#print axioms ground_of_path
#print axioms witness
#print axioms history_pass
#print axioms no_dominance
#print axioms recross_by_history
#print axioms recross
#print axioms mixed_iff
#print axioms certified4096
#print axioms certified58
#print axioms certified
#print axioms best_lower58
#print axioms best_lower
#print axioms potential_lower58
#print axioms potential_lower
end Winding.History.OpenPath.FiniteWindow
