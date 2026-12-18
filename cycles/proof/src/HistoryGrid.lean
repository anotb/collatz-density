import HistoryRotation

/-!
# A single source and a single half-grid point

The private bounds on an already chosen source are repeated from
WindingLean/ShiftCandidate.lean. Their proof only needs the source
inequalities. Here the source need not be a cycle point.
-/
namespace Winding.History
open Shift Real

noncomputable def hgt (q : ℤ) := height_shift (3/2) q

structure Witness (p q : ℤ) (D z : ℕ) (Y : ℝ) : Prop where
  high : High z
  dominant : Dominant (hgt q) p q D z
  boundary : grid q (hgt q z + 1) = 2 * Y
  rate : 3 < grid q p
  eligible : ∀ J, Eligible z Y J

variable {z k B D : ℕ} {x a : ℕ → ℕ} {p q : ℤ} {Y R : ℝ}

theorem selected_odd (hq : 0 < q) (hz : z%3 ≠ 0) (hf : High z)
    (hc : Dominant (hgt q) p q D z) : z%2 = 1 := by
  by_contra! hn
  have he : z%2 = 0 := by omega
  let t := shortcut z
  have ht : z = 2*t := by unfold t; rw [shortcut,ite_eq_left he]; omega
  have hhi : 2^48 ≤ t := hf 1
  have h₁ := strict_prefix hz hc 1 (by decide)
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
    (hp : ∀ j : ℕ, 0 < j → R ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3 / 2)) (J : ℕ) : Survives z Y J := by
  intro j hj _
  have hc : 0 < oddCount z j := by
    have he := oddCount_add z 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega, oddCount_one, ho] at he
    omega
  have hpow : (coeff z j : ℝ) < R ^ oddCount z j := by
    unfold coeff
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_left₀ hR (by norm_num) hc.ne'
  have h' := (mul_lt_mul_of_pos_right hpow (by positivity : 0 < 2 * Y)).trans_le (hp j hj)
  have he : (2 : ℝ) ^ j * shortcut^[j] z = (coeff z j : ℝ) * z + offset z j := by
    unfold coeff
    exact_mod_cast affine z j
  linarith only [h', he]

private theorem bounds (hq : 0 < q) (hcap : Cap p q B)
    (hf : 2 ^ 48 ≤ z) (ho : z % 2 = 1) (hm : z % 3 ≠ 0)
    (hy : 0 < Y) (hz : (z : ℝ) - 3 / 2 < 2 * Y)
    (hp : ∀ j : ℕ, 0 < j → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3 / 2)) :
    2 ^ 47 < Y ∧ Y < 2 ^ B ∧ ∀ J : ℕ, Eligible z Y J := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold Cap at hcap
  have hd : 0 < excess p q := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (q : ℝ)).trans hcap) (by positivity)
  have hg := grid_growth p hq
  have hR : 3 < grid q p := by linarith only [hg, div_pos hd hqr]
  have hodd := second_odd ho hR hy hz (hp 2 (by decide))
  have hf' : (2 : ℝ) ^ 48 + 3 ≤ z := by
    exact_mod_cast (show 2 ^ 48 + 3 ≤ z by omega)
  have h₁ := hp 1 (by decide)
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
    fun J => ⟨hodd, hm, by unfold delta; linarith only [hz], hdelta, all_virtual ho hR hy hp J⟩⟩
  by_contra! h
  exact (hb.trans hcap).not_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) hd.le)

theorem witness (C : Cycle k x a) (ho : ∀ i < k, x i%2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48) (hq : 0 < q)
    (hcap : Cap p q B) (D : ℕ) (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ z b r : ℕ, 47 ≤ b ∧ b < B ∧ (r : ℤ) < q ∧
      Witness p q D z (2^b * grid q r) := by
  obtain ⟨z,hz,hf,hc⟩ := selected C ho hnt hs (hgt q) D h
  have hodd := selected_odd hq hz hf hc
  let Y := grid q (hgt q z + 1 - q)
  have hy : 0 < Y := grid_pos q _
  have hY : grid q (hgt q z + 1) = 2 * Y := by
    calc
      _ = grid q (q + (hgt q z + 1 - q)) := congrArg (grid q) (by omega)
      _ = _ := by rw [grid_mul,grid_q hq]
  have hfirst : (z : ℝ) - 3/2 < 2 * Y := by
    rw [← hY]
    exact (height_spec (c := 3/2) le_rfl hq (hf 0)).2
  have hp : ∀ j, 0 < j → grid q p ^ oddCount z j * (2 * Y) ≤
      2 ^ j * ((shortcut^[j] z : ℝ) - 3/2) := by
    intro j hj
    have hh := grid_mono hq (strict_prefix hz hc j hj)
    rw [grid_mul, grid_pow, hY, grid_mul q (hgt q (shortcut^[j] z)),
      grid_pow, grid_q hq, mul_comm, mul_comm (grid q (hgt q (shortcut^[j] z)))] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (height_spec (c := 3/2) le_rfl hq (hf j)).1 (by positivity))
  obtain ⟨hl,hu,he⟩ := bounds hq hcap (hf 0) hodd hz hy hfirst hp
  obtain ⟨b,hb,hB,r,hr,hrq,heq⟩ := dyadic_grid hq hl hu
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  unfold Y at hY he
  rw [heq] at hY he
  refine ⟨z,b,r,hb,hB,hrq,hf,hc,hY,?_,he⟩
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold Cap at hcap
  have hd : 0 < excess p q := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * (q : ℝ)).trans hcap) (by positivity)
  linarith only [grid_growth p hq, div_pos hd hqr]

#print axioms selected_odd
#print axioms witness
end Winding.History
