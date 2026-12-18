import FourthJoint

/-! A 41-odd prefix bound for the faster moving grid. -/
namespace Winding.Slope.Bounded.Eight
open History Shift Real
noncomputable section

abbrev scale : ℤ := 520709556953927
abbrev numer : ℤ := 355843536792578423977756159879
abbrev denom8 : ℤ := 224512274978537352817333118609
abbrev intercept : ℤ := 655121731099206
abbrev seam : ℕ := 2523918562778869
abbrev oldEnd : ℕ := 2523918562778765
abbrev first : ℕ := 2523918562778749
abbrev stop : ℕ := 4300088629776711
abbrev period : ℕ := 4300088629776831
abbrev steps : ℤ := 6815479227973696

def row8 (r : ℕ) : ℕ := ((intercept + numer * ((r:ℤ)-16)) % denom8).toNat

theorem denom8_pos : 0 < denom8 := by decide

theorem cap106 : Cap numer denom8 106 := by
  norm_num [Cap,excess,numer,denom8]
  linarith only [log_intervals.1, log_intervals.2.2.2]

def rho : ℝ := excess numer denom8 / denom8

theorem gain : (98601:ℝ)/400000 < rho * 2^105 := by
  norm_num [rho,excess,numer,denom8]
  linarith only [log_intervals.1, log_intervals.2.2.2]

theorem rho_pos : 0 < rho := by
  exact pos_of_mul_pos_left (lt_trans (by norm_num) gain) (by positivity)

theorem growth : 3 < grid denom8 numer := by
  have hh : 3 * (1+rho) ≤ grid denom8 numer := grid_growth numer denom8_pos
  linarith only [hh, rho_pos]

/-- Integer upper bounds on the odd dates prior to a contradiction. -/
def latest (h : ℕ) : ℕ :=
  [0,1,3,4,6,7,9,11,12,14,15,17,19,20,22,23,25,26,28,30,31,33,34,36,37,39,41,42,
   44,45,47,48,50,51,53,54,56,57,58,59,60][h]?.getD 0

def budgetAt : ℕ → ℤ
  | 0 => 600000
  | h+1 => 3*budgetAt h + 400000*2^(latest h) - 98601*3^(h+1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem budget_check :
    (∀ h : Fin 41, latest h < 120 ∧ budgetAt h ≤ 600000*2^(latest h+1)) ∧
    budgetAt 41 < 0 := by decide +kernel

def potential (z i : ℕ) : ℤ :=
  400000 * offset z i + (600000 - 98601 * (oddCount z i:ℤ))*3^oddCount z i

variable {z i : ℕ} {a : ℤ}

private theorem growth_power (n : ℕ) :
    3^n * (1+(n:ℝ)*rho) ≤ grid denom8 numer ^ n := by
  have h := one_add_mul_le_pow (a := rho) (by linarith only [rho_pos]) n
  have h' := pow_le_pow_left₀ (show (0:ℝ) ≤ 3*(1+rho) by have := rho_pos; positivity)
    (show 3*(1+rho) ≤ grid denom8 numer from grid_growth numer denom8_pos) n
  rw [mul_pow] at h'
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans h'

private theorem potential_strict (hz : z%3 ≠ 0) (hf : High z)
    (ha : hgt denom8 z < a) (hc : Strong120 numer denom8 a z)
    (hbig : 2^105 ≤ grid denom8 a) (hi : 0 < i) (hb : i ≤ 120) :
    600000*2^i < potential z i := by
  have h₀ : (z:ℝ)-3/2 < grid denom8 a :=
    (height_spec (c := 3/2) le_rfl denom8_pos (hf 0)).2.trans_le
      (grid_mono denom8_pos (Int.add_one_le_iff.mpr ha))
  have hsize : size (shortcut^[i] z) 0 < size z i := by
    rw [size, oddCount_zero, size]
    omega
  have hs := hc i hb _ 0 (unit_forward hz i) (by decide) (Nat.zero_le _) hsize rfl
  have hs' : a + numer * (oddCount z i:ℤ) ≤ hgt denom8 (shortcut^[i] z) + denom8*i := by
    simp only [score, oddCount_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero] at hs
    exact sub_le_iff_le_add.mp hs
  have hg := grid_mono denom8_pos hs'
  rw [grid_mul,grid_pow,grid_mul,grid_pow,grid_q denom8_pos] at hg
  have ht : grid denom8 a * grid denom8 numer ^ oddCount z i ≤
      ((shortcut^[i] z:ℝ)-3/2)*2^i :=
    hg.trans (mul_le_mul_of_nonneg_right
      (height_spec (c := 3/2) le_rfl denom8_pos (hf i)).1 (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left (growth_power (oddCount z i)) (grid_pos denom8 a).le
  have h₂ := mul_le_mul_of_nonneg_left
    (gain.le.trans (mul_le_mul_of_nonneg_left hbig rho_pos.le))
    (show 0 ≤ (oddCount z i:ℝ)*3^oddCount z i by positivity)
  have h₃ := mul_lt_mul_of_pos_right h₀ (show (0:ℝ) < 3^oddCount z i by positivity)
  have he : (2:ℝ)^i * shortcut^[i] z = 3^oddCount z i*z + offset z i := by
    exact_mod_cast affine z i
  have hr : (600000:ℝ)*2^i < (potential z i:ℝ) := by
    unfold potential
    push_cast
    linarith only [h₁.trans ht,h₂,h₃,he]
  exact_mod_cast hr

private theorem delay (hh : oddCount z i ≤ 40)
    (h₁ : 600000*2^i < potential z i)
    (h₂ : potential z i ≤ budgetAt (oddCount z i)) : i ≤ latest (oddCount z i) := by
  have h₃ : budgetAt (oddCount z i) ≤ 600000*2^(latest (oddCount z i)+1) :=
    (budget_check.1 ⟨oddCount z i,by omega⟩).2
  by_contra! hn
  have h₄ := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
    (show latest (oddCount z i)+1 ≤ i by omega)
  linarith only [h₁,h₂,h₃,h₄]

private theorem induct_budget
    (hs : ∀ i, 0 < i → i ≤ 120 → 600000*2^i < potential z i) (hi : i ≤ 120) :
    oddCount z i ≤ 40 ∧ potential z i ≤ budgetAt (oddCount z i) ∧
    i ≤ latest (oddCount z i) := by
  induction i with
  | zero => simp [oddCount_zero, potential, budgetAt,offset]
  | succ i ih =>
    obtain ⟨hj,hv,hb⟩ := ih (by omega)
    have hu : potential z (i+1) ≤ budgetAt (oddCount z (i+1)) := by
      rcases (show shortcut^[i] z % 2 = 0 ∨ shortcut^[i] z % 2 = 1 by omega) with hm|hm
      · simpa [potential,oddCount_succ,hm,offset] using hv
      · have h₀ : potential z (i+1) =
            3*potential z i + 400000*2^i - 98601*3^(oddCount z i+1) := by
          unfold potential
          rw [oddCount_succ,offset,hm]
          push_cast
          rw [pow_succ]
          ring
        rw [h₀,oddCount_succ,hm,budgetAt]
        have hp := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hb
        linarith only [hp,hv]
    have hl := hs (i+1) (by omega) hi
    have hh : oddCount z (i+1) ≤ 40 := by
      by_contra! hn
      have he : oddCount z (i+1) = 41 := by rw [oddCount_succ] at hn ⊢; omega
      rw [he] at hu
      have hp : (0:ℤ) < 600000*2^(i+1) := by positivity
      exact (hp.trans (hl.trans_le hu)).not_ge budget_check.2.le
    exact ⟨hh,hu,delay hh hl hu⟩

theorem grid_cap (hz : z%3 ≠ 0) (hf : High z)
    (ha : hgt denom8 z < a) (hc : Strong120 numer denom8 a z) :
    grid denom8 a < 2^105 := by
  by_contra! h
  have hv := induct_budget (z := z) (i := 120) (fun _ => potential_strict hz hf ha hc h) le_rfl
  exact (show latest (oddCount z 120) < 120 from
    (budget_check.1 ⟨oddCount z 120,by have := hv.1; omega⟩).1).not_ge hv.2.2

theorem integer_cap (hz : z%3 ≠ 0) (hf : High z)
    (ha : hgt denom8 z < a) (hc : Strong120 numer denom8 a z) :
    z < 2^105+3 := by
  have h₀ : (z:ℝ)-3/2 < grid denom8 a :=
    (height_spec (c := 3/2) le_rfl denom8_pos (hf 0)).2.trans_le
      (grid_mono denom8_pos (Int.add_one_le_iff.mpr ha))
  exact_mod_cast (show (z:ℝ) < 2^105+3 by linarith only [h₀, grid_cap hz hf ha hc])

#print axioms denom8_pos
#print axioms cap106
#print axioms gain
#print axioms rho_pos
#print axioms growth
#print axioms budget_check
#print axioms grid_cap
#print axioms integer_cap
end
end Winding.Slope.Bounded.Eight
