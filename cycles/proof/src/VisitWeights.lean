import Period

/-!
# Short runs below an odd-departure threshold

Adapt the open-path comparison from WindowBlocks to all run lengths
through 24. Each full group pays for every visit. A shorter group can
borrow at most 6614 units from its first subsequent high departure.
-/

namespace Winding.Visit
open Finset Real

structure Span (k : ℕ) (x a : ℕ → ℕ) : Prop where
  positive : ∀ i < k, 0 < x i
  step : ∀ i < k, 2 ^ a i * x (i + 1) = 3 * x i + 1

private abbrev D : ℕ := 100000000

private def low (j : ℕ) : ℕ := Nat.log2 (3 ^ j)
private def high (j : ℕ) : ℕ := if j = 0 then 0 else low j + 1

private def forward (j : ℕ) : ℕ :=
  10000 * D * 2 ^ high j / ((D + 23) * 3 ^ j) - 1

private def backward (j : ℕ) : ℕ :=
  10000 * 3 ^ j / 2 ^ low j - 1

private def weight (s i : ℕ) : ℕ :=
  if s ≤ i then forward (i - s) else backward (s - i)

/-- Exact checks of all exponents and both directions of comparison. -/
private theorem comparison_table : ∀ j : Fin 24,
    (j.val = 0 ∨ 2 ^ low j.val < 3 ^ j.val) ∧
    (D + 23) * 3 ^ j.val < D * 2 ^ (low j.val + 1) ∧
    (forward j.val + 1) * ((D + 23) * 3 ^ j.val) ≤ 10000 * D * 2 ^ high j.val ∧
    (backward j.val + 1) * 2 ^ low j.val ≤ 10000 * 3 ^ j.val ∧
    forward j.val ≤ 20000 ∧ backward j.val ≤ 20000 := by
  decide +kernel

/- All possible lengths and positions of a largest low departure.
The maximum shortfall is 6614 scaled units for a run of eight. -/
set_option maxHeartbeats 3000000 in
private theorem weight_sum : ∀ l : Fin 25, ∀ s : Fin 24, s.val < l.val →
    14019 * l.val ≤ (∑ i ∈ range l.val, weight s.val i) +
      (if l.val = 24 then 0 else 6614) := by
  decide +kernel

variable {k : ℕ} {x a : ℕ → ℕ}

/-- On a span of j ≤ 23 steps the accumulated relative error is at most j/D.
The proof keeps both the clock and all bounds integral. -/
private theorem stretch (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (u j : ℕ) (hj : j < 24) (hk : u + j < k) :
    ∃ d : ℕ, 3 ^ j * x u ≤ 2 ^ d * x (u + j) ∧
      D * 2 ^ d * x (u + j) ≤ (D + j) * 3 ^ j * x u := by
  induction j with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨d, hlo, hhi⟩ := ih (by omega) (by omega)
    have hy : D + j ≤ x (u + j) := by
      have := hf (u + j) (by omega)
      unfold D
      omega
    have he : D * 2 ^ d ≤ 3 ^ j * x u := by
      apply Nat.le_of_mul_le_mul_right _ (by unfold D; omega : 0 < D + j)
      calc
        _ ≤ D * 2 ^ d * x (u + j) := Nat.mul_le_mul_left _ hy
        _ ≤ _ := hhi
        _ = _ := by ring
    have hs : 2 ^ (d + a (u + j)) * x (u + (j + 1)) =
        2 ^ d * (3 * x (u + j) + 1) := by
      rw [pow_add, mul_assoc, ← Nat.add_assoc, C.step (u + j) (by omega)]
    refine ⟨d + a (u + j), ?_, ?_⟩
    · rw [hs, pow_succ]
      calc
        _ = 3 * (3 ^ j * x u) := by ring
        _ ≤ 3 * (2 ^ d * x (u + j)) := Nat.mul_le_mul_left _ hlo
        _ ≤ 2 ^ d * (3 * x (u + j) + 1) := by
          rw [← mul_assoc, mul_comm 3, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    · rw [mul_assoc D, hs, pow_succ]
      calc
        _ = 3 * (D * 2 ^ d * x (u + j)) + D * 2 ^ d := by ring
        _ ≤ 3 * ((D + j) * 3 ^ j * x u) + 3 ^ j * x u :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hhi) he
        _ ≤ 3 * ((D + j) * 3 ^ j * x u) + 3 * (3 ^ j * x u) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) _
        _ = _ := by ring

private theorem forward_bound {j d X Y : ℕ} (hj : j < 24) (hx : 0 < X)
    (hmax : Y ≤ X) (hlo : 3 ^ j * X ≤ 2 ^ d * Y)
    (hhi : D * 2 ^ d * Y ≤ (D + j) * 3 ^ j * X) :
    (forward j + 1) * Y ≤ 10000 * X ∧ forward j ≤ 20000 := by
  obtain ⟨hexp, _, hw, _, hw', _⟩ := comparison_table ⟨j, hj⟩
  have hd : 3 ^ j ≤ 2 ^ d :=
    Nat.le_of_mul_le_mul_right (hlo.trans (Nat.mul_le_mul_left _ hmax)) hx
  have hl : high j ≤ d := by
    change j = 0 ∨ 2 ^ low j < 3 ^ j at hexp
    rcases hexp with rfl | hj'
    · simp [high]
    · have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hj'.trans_le hd)
      unfold high
      split <;> omega
  have hg : D * 2 ^ high j * Y ≤ (D + 23) * 3 ^ j * X :=
    (Nat.mul_le_mul_right Y (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide) hl))).trans
      (hhi.trans (Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ (by omega))))
  refine ⟨?_, hw'⟩
  apply Nat.le_of_mul_le_mul_right _ (by unfold D; positivity : 0 < (D + 23) * 3 ^ j)
  calc
    _ = (forward j + 1) * ((D + 23) * 3 ^ j) * Y := by ring
    _ ≤ 10000 * D * 2 ^ high j * Y := Nat.mul_le_mul_right Y hw
    _ = 10000 * (D * 2 ^ high j * Y) := by ring
    _ ≤ 10000 * ((D + 23) * 3 ^ j * X) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

private theorem backward_bound {j d X Y : ℕ} (hj : j < 24) (hx : 0 < X)
    (hmax : Y ≤ X) (hlo : 3 ^ j * Y ≤ 2 ^ d * X)
    (hhi : D * 2 ^ d * X ≤ (D + j) * 3 ^ j * Y) :
    (backward j + 1) * Y ≤ 10000 * X ∧ backward j ≤ 20000 := by
  obtain ⟨_, hexp, _, hw, _, hw'⟩ := comparison_table ⟨j, hj⟩
  have hd : D * 2 ^ d ≤ (D + 23) * 3 ^ j := by
    apply Nat.le_of_mul_le_mul_right _ hx
    exact hhi.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hmax)
  have hl : d ≤ low j := by
    by_contra! h
    exact (hd.trans_lt hexp).not_ge (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right (by decide) h))
  have hg := hlo.trans (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide) hl))
  refine ⟨?_, hw'⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ low j)
  calc
    _ = (backward j + 1) * 2 ^ low j * Y := by ring
    _ ≤ 10000 * 3 ^ j * Y := Nat.mul_le_mul_right Y hw
    _ = 10000 * (3 ^ j * Y) := by ring
    _ ≤ 10000 * (2 ^ low j * X) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

/-- The chosen maximum controls every weight in the block. -/
private theorem weight_bound (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {b s i l : ℕ} (hk : b + l ≤ k) (hl : l ≤ 24) (hs : s < l) (hi : i < l)
    (hm : x (b + i) ≤ x (b + s)) :
    (weight s i + 1) * x (b + i) ≤ 10000 * x (b + s) ∧ weight s i ≤ 20000 := by
  have hx := C.positive (b + s) (by omega)
  unfold weight
  split
  · obtain ⟨d, h₁, h₂⟩ := stretch C hf (b + s) (i - s) (by omega) (by omega)
    rw [show b + s + (i - s) = b + i by omega] at h₁ h₂
    exact forward_bound (by omega) hx hm h₁ h₂
  · obtain ⟨d, h₁, h₂⟩ := stretch C hf (b + i) (s - i) (by omega) (by omega)
    rw [show b + i + (s - i) = b + s by omega] at h₁ h₂
    exact backward_bound (by omega) hx hm h₁ h₂

noncomputable def price (z : ℕ) : ℝ := log (1 + 1 / (3 * (z : ℝ)))

theorem price_lower {z : ℕ} (hz : 0 < z) :
    1 / (3 * (z : ℝ) + 1) ≤ price z := by
  unfold price
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  apply le_of_eq
  rw [show 1 + 1 / (3 * (z : ℝ)) = (3 * z + 1) / (3 * z) by field_simp, inv_div]
  field_simp
  ring

private theorem price_weight {X Y w H : ℕ} (hy : 2 ^ 48 ≤ Y) (hH : 3 * X + 1 ≤ H)
    (hw : (w + 1) * Y ≤ 10000 * X ∧ w ≤ 20000) :
    (w : ℝ) ≤ 10000 * (H : ℝ) * price Y := by
  have hm : w * (3 * Y + 1) ≤ 10000 * H := by
    obtain ⟨hw₁, hw₂⟩ := hw
    rw [show (w + 1) * Y = w * Y + Y by ring] at hw₁
    rw [show w * (3 * Y + 1) = 3 * (w * Y) + w by ring]
    omega
  calc
    (w : ℝ) ≤ 10000 * (H : ℝ) / (3 * Y + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
    _ = 10000 * (H : ℝ) * (1 / (3 * Y + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price_lower (by omega)) (by positivity)

abbrev H : ℕ := 2 ^ 73
abbrev M : ℕ := 3 * H + 1

noncomputable def cost (z : ℕ) : ℝ := 10000 * (M : ℝ) * price z

/-- A uniform lower bound on all contiguous runs of at most 24 low inputs. -/
theorem low_run (C : Span k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {b l : ℕ} (hk : b + l ≤ k) (hl : l ≤ 24) (hlo : ∀ i < l, x (b + i) ≤ H) :
    14019 * (l : ℝ) ≤ (∑ i ∈ range l, cost (x (b + i))) +
      (if l = 24 then 0 else 6614) := by
  by_cases hzero : l = 0
  · simp [hzero]
  obtain ⟨s, hs, hm⟩ := exists_max_image (range l) (fun i => x (b + i))
    (nonempty_range_iff.mpr hzero)
  have hs' := mem_range.mp hs
  have hw : 14019 * l ≤ (∑ i ∈ range l, weight s i) + (if l = 24 then 0 else 6614) :=
    weight_sum ⟨l, by omega⟩ ⟨s, by omega⟩ hs'
  calc
    14019 * (l : ℝ) ≤ (∑ i ∈ range l, (weight s i : ℝ)) +
        (if l = 24 then 0 else 6614) := by
      by_cases h : l = 24
      · rw [ite_eq_left h] at hw ⊢
        exact_mod_cast hw
      · rw [ite_eq_right h] at hw ⊢
        exact_mod_cast hw
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hm' : 3 * x (b + s) + 1 ≤ M := Nat.add_le_add (Nat.mul_le_mul_left _ (hlo s hs')) le_rfl
      exact price_weight (hf (b + i) (by omega)) hm'
        (weight_bound C hf hk hl hs' hi' (hm i hi))

#print axioms low_run
end Winding.Visit
