import VisitWeights

/-!
# Count low odd departures by runs

Split into 24 low inputs, or a shorter run and its first high successor.
Only the final unfinished run can leave any shortfall.
-/

namespace Winding.Visit
open Finset Real

/-- Count dates, retaining multiplicity if the path repeats. -/
def visits (x : ℕ → ℕ) (L : ℕ) : ℕ :=
  ((range L).filter fun i => x i ≤ H).card

private noncomputable def balance (x : ℕ → ℕ) (b l : ℕ) : ℝ :=
  ∑ i ∈ range l, ((if x (b + i) ≤ H then 14019 else 0) - cost (x (b + i)))

private theorem split_balance (x : ℕ → ℕ) (b s t : ℕ) :
    balance x b (s + t) = balance x b s + balance x (b + s) t := by
  unfold balance
  rw [sum_range_add]
  simp only [Nat.add_assoc]

variable {k b l : ℕ} {x a : ℕ → ℕ}

private theorem low_balance (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (hk : b + l ≤ k) (hl : l ≤ 24) (hlo : ∀ i < l, x (b + i) ≤ H) :
    balance x b l ≤ if l = 24 then 0 else 6614 := by
  have hw := low_run C hf hk hl hlo
  have hh : ∑ i ∈ range l, (if x (b + i) ≤ H then (14019 : ℝ) else 0) =
      ∑ _i ∈ range l, (14019 : ℝ) := by
    apply sum_congr rfl
    intro i hi
    exact ite_eq_left (hlo i (mem_range.mp hi))
  unfold balance
  rw [sum_sub_distrib, hh, sum_const, card_range, nsmul_eq_mul]
  linarith only [hw]

/-- An odd successor of a low input is at most (3H+1)/2. This pays
for any unfinished group directly preceding a high input. -/
private theorem after_low (C : Span k x a) (ho : ∀ i < k, x i % 2 = 1)
    {i : ℕ} (hi : i + 1 < k) (hlo : x i ≤ H) : 6666 ≤ cost (x (i + 1)) := by
  have he := C.step i (by omega)
  have hd : 0 < a i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at he
    have h₁ := ho i (by omega)
    have h₂ := ho (i + 1) hi
    omega
  have hpow : 2 ≤ 2 ^ a i :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a i from hd)
  have hh := Nat.mul_le_mul_right (x (i + 1)) hpow
  have hm : 6666 * (3 * x (i + 1) + 1) ≤ 10000 * M := by
    unfold M H at *
    omega
  unfold cost
  calc
    (6666 : ℝ) ≤ 10000 * (M : ℝ) / (3 * x (i + 1) + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
    _ = 10000 * (M : ℝ) * (1 / (3 * x (i + 1) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price_lower (C.positive _ hi)) (by positivity)

private theorem close_run (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (ho : ∀ i < k, x i % 2 = 1) (hk : b + l < k) (hl : l < 24)
    (hlo : ∀ i < l, x (b + i) ≤ H) (hhi : H < x (b + l)) :
    balance x b (l + 1) ≤ 0 := by
  have hs : balance x b (l + 1) = balance x b l - cost (x (b + l)) := by
    unfold balance
    rw [sum_range_succ, ite_eq_right hhi.not_ge, zero_sub, sub_eq_add_neg]
  rw [hs]
  by_cases hz : l = 0
  · have hp := price_lower (C.positive _ hk)
    have hnon : 0 ≤ cost (x (b + l)) :=
      mul_nonneg (by positivity) (le_trans (by positivity) hp)
    have hzero : balance x b l = 0 := by simp [balance, hz]
    linarith only [hnon, hzero]
  · have hp := after_low C ho (i := b + (l - 1)) (by omega) (hlo _ (by omega))
    rw [show b + (l - 1) + 1 = b + l by omega] at hp
    have h := low_balance C hf hk.le hl.le hlo
    rw [ite_eq_right hl.ne] at h
    linarith only [h, hp]

/-- The only possible loss is one unfinished terminal run. -/
private theorem balance_bound (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (ho : ∀ i < k, x i % 2 = 1) (b l : ℕ) (hk : b + l ≤ k) :
    balance x b l ≤ 6614 := by
  induction l using Nat.strong_induction_on generalizing b with
  | h l ih =>
    by_cases hhigh : ∃ i, i < min l 24 ∧ H < x (b + i)
    · let j := Nat.find hhigh
      have hj : j < min l 24 ∧ H < x (b + j) := Nat.find_spec hhigh
      have hlo : ∀ i < j, x (b + i) ≤ H := by
        intro i hi
        by_contra! h
        exact (Nat.find_min hhigh hi) ⟨hi.trans hj.1, h⟩
      have h₁ := close_run C hf ho (b := b) (l := j) (by omega) (by omega) hlo hj.2
      have h₂ := ih (l - (j + 1)) (by omega) (b + (j + 1)) (by omega)
      have he := split_balance x b (j + 1) (l - (j + 1))
      rw [Nat.add_sub_of_le (by omega)] at he
      linarith only [he, h₁, h₂]
    · push Not at hhigh
      by_cases hl : l ≤ 24
      · have h := low_balance C hf hk hl (fun i hi => hhigh i (by omega))
        exact h.trans (by split <;> norm_num)
      · have h₁ := low_balance C hf (b := b) (l := 24) (by omega) le_rfl
          (fun i hi => hhigh i (by omega))
        rw [ite_eq_left rfl] at h₁
        have h₂ := ih (l - 24) (by omega) (b + 24) (by omega)
        have he := split_balance x b 24 (l - 24)
        rw [Nat.add_sub_of_le (by omega)] at he
        linarith only [he, h₁, h₂]

/-- Uniform finite-path occupation inequality; no closure is needed. -/
theorem occupation (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (ho : ∀ i < k, x i % 2 = 1) :
    14019 * (visits x k : ℝ) ≤
      10000 * (M : ℝ) * (∑ i ∈ range k, price (x i)) + 6614 := by
  have h := balance_bound C hf ho 0 k (by omega)
  unfold balance at h
  simp only [Nat.zero_add] at h
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h
  unfold cost at h
  rw [← mul_sum] at h
  unfold visits
  linarith only [h]

#print axioms occupation
end Winding.Visit
