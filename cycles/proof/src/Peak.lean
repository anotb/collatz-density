import Period

/-!
# An ordinary peak forced by short windows

For each complete block of twelve odd departures, compare every departure
with a largest one. Integer weights absorb the additive terms and the
difference between log(1 + 1/(3x)) and 1/(3x).
-/

namespace Winding
open Finset Real

namespace Peak

private abbrev D : ℕ := 100000000

private def low (j : ℕ) : ℕ := Nat.log2 (3 ^ j)
private def high (j : ℕ) : ℕ := if j = 0 then 0 else low j + 1

private def forward (j : ℕ) : ℕ :=
  10000 * D * 2 ^ high j / ((D + 11) * 3 ^ j) - 1

private def backward (j : ℕ) : ℕ :=
  10000 * 3 ^ j / 2 ^ low j - 1

private def weight (s i : ℕ) : ℕ :=
  if s ≤ i then forward (i - s) else backward (s - i)

/-- Exact checks of all exponents and both directions of comparison. -/
private theorem comparison_table : ∀ j : Fin 12,
    (j.val = 0 ∨ 2 ^ low j.val < 3 ^ j.val) ∧
    (D + 11) * 3 ^ j.val < D * 2 ^ (low j.val + 1) ∧
    (forward j.val + 1) * ((D + 11) * 3 ^ j.val) ≤ 10000 * D * 2 ^ high j.val ∧
    (backward j.val + 1) * 2 ^ low j.val ≤ 10000 * 3 ^ j.val ∧
    forward j.val ≤ 20000 ∧ backward j.val ≤ 20000 := by
  decide +kernel

/-- The least of the twelve weight sums is 167086, at the first date. -/
private theorem weight_sum : ∀ s : Fin 12, 167086 ≤ ∑ i ∈ range 12, weight s.val i := by
  decide +kernel

variable {k : ℕ} {x a : ℕ → ℕ}

/-- On a span of j ≤ 11 steps the accumulated relative error is at most j/D.
The proof keeps both the clock and all bounds integral. -/
private theorem stretch (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (u j : ℕ) (hj : j < 12) (hk : u + j < k) :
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

private theorem forward_bound {j d X Y : ℕ} (hj : j < 12) (hx : 0 < X)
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
  have hg : D * 2 ^ high j * Y ≤ (D + 11) * 3 ^ j * X :=
    (Nat.mul_le_mul_right Y (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide) hl))).trans
      (hhi.trans (Nat.mul_le_mul_right X (Nat.mul_le_mul_right _ (by omega))))
  refine ⟨?_, hw'⟩
  apply Nat.le_of_mul_le_mul_right _ (by unfold D; positivity : 0 < (D + 11) * 3 ^ j)
  calc
    _ = (forward j + 1) * ((D + 11) * 3 ^ j) * Y := by ring
    _ ≤ 10000 * D * 2 ^ high j * Y := Nat.mul_le_mul_right Y hw
    _ = 10000 * (D * 2 ^ high j * Y) := by ring
    _ ≤ 10000 * ((D + 11) * 3 ^ j * X) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

private theorem backward_bound {j d X Y : ℕ} (hj : j < 12) (hx : 0 < X)
    (hmax : Y ≤ X) (hlo : 3 ^ j * Y ≤ 2 ^ d * X)
    (hhi : D * 2 ^ d * X ≤ (D + j) * 3 ^ j * Y) :
    (backward j + 1) * Y ≤ 10000 * X ∧ backward j ≤ 20000 := by
  obtain ⟨_, hexp, _, hw, _, hw'⟩ := comparison_table ⟨j, hj⟩
  have hd : D * 2 ^ d ≤ (D + 11) * 3 ^ j := by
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
private theorem weight_bound (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {b s i : ℕ} (hk : b + 12 ≤ k) (hs : s < 12) (hi : i < 12)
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

private noncomputable def price (z : ℕ) : ℝ := log (1 + 1 / (3 * (z : ℝ)))

private theorem price_lower {z : ℕ} (hz : 0 < z) :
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

private theorem block (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {H : ℕ} (hH : ∀ i < k, 3 * x i + 1 ≤ H) (b : ℕ) (hk : b + 12 ≤ k) :
    (167086 : ℝ) ≤ ∑ i ∈ range 12, 10000 * (H : ℝ) * price (x (b + i)) := by
  obtain ⟨s, hs, hm⟩ := exists_max_image (range 12) (fun i => x (b + i))
    (nonempty_range_iff.mpr (by decide))
  have hs' := mem_range.mp hs
  have hw : 167086 ≤ ∑ i ∈ range 12, weight s i := weight_sum ⟨s, hs'⟩
  calc
    (167086 : ℝ) ≤ ∑ i ∈ range 12, (weight s i : ℝ) := by exact_mod_cast hw
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact price_weight (hf (b + i) (by omega)) (hH (b + s) (by omega))
        (weight_bound C hf hk hs' hi' (hm i hi))

private theorem blocks (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {H : ℕ} (hH : ∀ i < k, 3 * x i + 1 ≤ H) (n : ℕ) (hn : n * 12 ≤ k) :
    (n : ℝ) * 167086 ≤ ∑ i ∈ range (n * 12), 10000 * (H : ℝ) * price (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih (by omega)) (block C hf hH (n * 12) hn)

/-- At this scale complete disjoint blocks suffice even after discarding
the at most eleven remaining departures. -/
private theorem total_lower (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    {H : ℕ} (hH : ∀ i < k, 3 * x i + 1 ≤ H) (hk : 2048 ≤ k) :
    13800 * (k : ℝ) < 10000 * (H : ℝ) * ∑ i ∈ range k, price (x i) := by
  have hcount : 13800 * k < k / 12 * 167086 := by omega
  have hn : k / 12 * 12 ≤ k := by omega
  rw [mul_sum]
  calc
    13800 * (k : ℝ) < ((k / 12 : ℕ) : ℝ) * 167086 := by exact_mod_cast hcount
    _ ≤ _ := blocks C hf hH (k / 12) hn
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
      intro i hi _
      have hp := price_lower (C.positive i (mem_range.mp hi))
      exact mul_nonneg (by positivity) (le_trans (by positivity) hp)

/-- The log corrections telescope exactly on a closed path. -/
private theorem total_price (C : Cycle k x a) :
    ∑ i ∈ range k, price (x i) = (clock k a : ℝ) * log 2 - k * log 3 := by
  have hs : ∑ i ∈ range k, price (x i) =
      ∑ i ∈ range k, ((log (x (i + 1)) - log (x i)) + (a i : ℝ) * log 2 - log 3) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hx : 0 < (x i : ℝ) := by exact_mod_cast C.positive i hi'
    have he : (2 : ℝ) ^ a i * x (i + 1) = 3 * (x i : ℝ) + 1 := by
      exact_mod_cast C.step i hi'
    have hy : (x (i + 1) : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      exact (ne_of_gt (by positivity : 0 < 3 * (x i : ℝ) + 1)) he.symm
    unfold price
    rw [show 1 + 1 / (3 * (x i : ℝ)) =
        (3 * x i + 1) / (3 * x i) by field_simp,
      log_div (by positivity) (by positivity), log_mul (by norm_num) hx.ne',
      ← he, log_mul (by positivity) hy, log_pow]
    ring
  rw [hs, sum_sub_distrib, sum_add_distrib, sum_range_sub (fun i => log (x i)),
    C.closed, sub_self, zero_add, ← sum_mul, ← Nat.cast_sum, sum_const, card_range,
    nsmul_eq_mul]
  rfl

/-- A small upper bound on the mean logarithmic correction forces a large
ordinary value at the step immediately after some odd departure. -/
theorem peak_departure (C : Cycle k x a) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (hk : 2048 ≤ k) {H : ℕ} {p q : ℤ} (hq : 0 < q)
    (hrate : (clock k a : ℤ) * q ≤ (k : ℤ) * p)
    (hprice : (H : ℝ) * ((p : ℝ) * log 2 / q - log 3) ≤ 138 / 100) :
    ∃ i < k, H < 3 * x i + 1 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hclock : (clock k a : ℝ) ≤ (k : ℝ) * p / q :=
    (le_div_iff₀ hqr).mpr (by exact_mod_cast hrate)
  have hu : ∑ i ∈ range k, price (x i) ≤
      (k : ℝ) * ((p : ℝ) * log 2 / q - log 3) := by
    rw [total_price C, mul_sub]
    apply sub_le_sub _ le_rfl
    calc
      _ ≤ ((k : ℝ) * p / q) * log 2 :=
        mul_le_mul_of_nonneg_right hclock (log_pos (by norm_num)).le
      _ = _ := by ring
  by_contra! hH
  apply (total_lower C hf hH hk).not_ge
  calc
    _ ≤ 10000 * (H : ℝ) * ((k : ℝ) * ((p : ℝ) * log 2 / q - log 3)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 10000 * (k : ℝ) * ((H : ℝ) * ((p : ℝ) * log 2 / q - log 3)) := by ring
    _ ≤ 10000 * (k : ℝ) * (138 / 100) := mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by ring

/-- Place a large value at an explicit ordinary time strictly inside one traversal. -/
theorem ordinary_peak (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    {H : ℕ} (h : ∃ i < k, H < 3 * x i + 1) :
    ∃ t < k + clock k a, H < ordinary^[t] (x 0) := by
  obtain ⟨i, hi, hx⟩ := h
  let t := i + clock i a + 1
  have ht : H < ordinary^[t] (x 0) := by
    unfold t
    rw [Function.iterate_succ_apply', ordinary_at ho C.step i hi.le, ordinary,
      ho i hi, ite_eq_right (by decide)]
    exact hx
  by_cases hh : t < k + clock k a
  · exact ⟨t, hh, ht⟩
  · have hc : clock i a ≤ clock k a := sum_le_sum_of_subset (range_mono hi.le)
    have he : t = k + clock k a := by unfold t at *; omega
    rw [he, ordinary_returns C ho] at ht
    exact ⟨0, by omega, ht⟩

end Peak

variable {k : ℕ} {x a : ℕ → ℕ}

/-- The 79-bit grid forces a value above 2^80 in an ordinary traversal. -/
theorem peak80 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 79 890638885193) :
    ∃ t < k + clock k a, 2 ^ 80 < ordinary^[t] (x 0) := by
  have hf := departure_floor C ho hnt hsmall
  have hk := (period79 C ho hnt hsmall hgrid).1
  have hrate := rate_cap C ho hnt (p := 1411629234715) (q := 890638885193)
    (by decide) estimates79.2.1 hsmall hgrid
  apply Peak.ordinary_peak C ho
  apply Peak.peak_departure C hf (by omega) (by decide) hrate
  rw [Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ 80 * (875432246701 / 10 ^ 36) :=
      mul_le_mul_of_nonneg_left estimates79.2.2.1.le (by positivity)
    _ ≤ _ := by norm_num

/-- The 88-bit grid forces a value above 2^90 in an ordinary traversal. -/
theorem peak90 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 88 11571718688839) :
    ∃ t < k + clock k a, 2 ^ 90 < ordinary^[t] (x 0) := by
  have hf := departure_floor C ho hnt hsmall
  have hk := (period88 C ho hnt hsmall hgrid).1
  have hrate := rate_cap C ho hnt (p := 18340740190704) (q := 11571718688839)
    (by decide) estimates88.2.1 hsmall hgrid
  apply Peak.ordinary_peak C ho
  apply Peak.peak_departure C hf (by omega) (by decide) hrate
  rw [Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ 90 * (1114500196 / 10 ^ 36) :=
      mul_le_mul_of_nonneg_left estimates88.2.2.1.le (by positivity)
    _ ≤ _ := by norm_num

#print axioms Peak.peak_departure
#print axioms Peak.ordinary_peak
#print axioms peak80
#print axioms peak90
end Winding
