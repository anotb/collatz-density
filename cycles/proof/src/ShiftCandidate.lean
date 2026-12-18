import ShiftHeight

/-!
# Necessary conditions for a shifted upper crossing

The grid parameter Y is half the full boundary Z. For z = 4u + 3 the
displacement δ is Y − (2u + 3/4). Every nonempty virtual prefix must
lie strictly above 3/2.
-/

namespace Winding.Shift
open Finset Real

def coeff (z j : ℕ) : ℕ := 3 ^ oddCount z j

theorem coeff_pos (z j : ℕ) : 0 < coeff z j := by unfold coeff; positivity

noncomputable def delta (z : ℕ) (Y : ℝ) : ℝ := Y - ((z : ℝ) / 2 - 3 / 4)

/-- Affine virtual prefix, with the positive denominator 2^j cleared. -/
def Survives (z : ℕ) (Y : ℝ) (J : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ J →
    (3 / 2 : ℝ) * 2 ^ j < (coeff z j : ℝ) * ((z : ℝ) - 2 * Y) + offset z j

/-- Necessary conditions at a single grid point. -/
def Eligible (z : ℕ) (Y : ℝ) (J : ℕ) : Prop :=
  z % 4 = 3 ∧ z % 3 ≠ 0 ∧ 0 < delta z Y ∧ delta z Y < 5 / 12 ∧ Survives z Y J

/-- Exact finite condition. Only the first J virtual prefixes are used. -/
def GridCheck (B : ℕ) (q : ℤ) (J : ℕ) : Prop :=
  ∀ b : ℕ, 47 ≤ b → b < B → ∀ r : ℤ, 0 ≤ r → r < q →
  ∀ z : ℕ, Eligible z (2 ^ b * grid q r) J →
    ∃ t : ℕ, shortcut^[t] z < 2 ^ 48

variable {z J k B : ℕ} {x a : ℕ → ℕ} {p q : ℤ} {Y R : ℝ}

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

/-- Arithmetic cutoff for the half-grid. -/
def Cap (p q : ℤ) (B : ℕ) : Prop :=
  5 * (q : ℝ) < 12 * 2 ^ B * excess p q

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

/-- One departure, one grid point, and every virtual prefix length. -/
theorem candidate (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hf : ∀ i < k, 2 ^ 48 ≤ x i) (hq : 0 < q) (hcap : Cap p q B)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ i < k, (∀ t : ℕ, 2 ^ 48 ≤ shortcut^[t] (x i)) ∧
      ∃ b : ℕ, 47 ≤ b ∧ b < B ∧ ∃ r : ℤ, 0 ≤ r ∧ r < q ∧
        ∀ J : ℕ, Eligible (x i) (2 ^ b * grid q r) J := by
  obtain ⟨i, hi, hs, m, hz, hp⟩ :=
    real_prefix C ho hf (c := 3 / 2) (by norm_num) le_rfl hq h
  have he : grid q m = 2 * grid q (m - q) := by
    calc
      grid q m = grid q (q + (m - q)) := congrArg (grid q) (by omega)
      _ = _ := by rw [grid_mul, grid_q hq]
  rw [he] at hz hp
  obtain ⟨hl, hu, he'⟩ := bounds hq hcap (hf i hi) (ho i hi) (unit_mod_three C hi)
    (grid_pos q _) hz hp
  obtain ⟨b, hfb, hbb, r, hr, hrq, hy⟩ := dyadic_grid hq hl hu
  rw [hy] at he'
  exact ⟨i, hi, hs, b, hfb, hbb, r, hr, hrq, he'⟩

theorem shifted_rate (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hq : 0 < q) (hcap : Cap p q B)
    (hsmall : SmallDescent 48) (hgrid : GridCheck B q J) :
    (clock k a : ℤ) * q ≤ (k : ℤ) * p := by
  by_contra! h
  obtain ⟨i, _, hs, b, hfb, hbb, r, hr, hrq, hw⟩ :=
    candidate C ho (departure_floor C ho hnt hsmall) hq hcap h
  obtain ⟨t, ht⟩ := hgrid b hfb hbb r hr hrq (x i) (hw J)
  exact ht.not_ge (hs t)

#print axioms candidate
#print axioms shifted_rate
end Winding.Shift
