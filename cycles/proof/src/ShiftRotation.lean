import Period

/-!
# Shortcut paths and a strict prefix rotation

A shortcut path is indexed at every halving, including the halving in
an odd step. The integer drift is measured on this clock.
-/

namespace Winding.Shift
open Finset

def oddCount (z j : ℕ) : ℕ := ∑ i ∈ range j, shortcut^[i] z % 2

@[simp] theorem oddCount_zero (z : ℕ) : oddCount z 0 = 0 := by simp [oddCount]

@[simp] theorem oddCount_one (z : ℕ) : oddCount z 1 = z % 2 := by simp [oddCount]

theorem oddCount_succ (z j : ℕ) :
    oddCount z (j + 1) = oddCount z j + shortcut^[j] z % 2 := by
  exact sum_range_succ _ _

theorem oddCount_add (z s t : ℕ) :
    oddCount z (s + t) = oddCount z s + oddCount (shortcut^[s] z) t := by
  unfold oddCount
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm s i, Function.iterate_add_apply]

/-- Additive part of the shortcut affine identity, scaled by 2^j. -/
def offset (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 ^ (shortcut^[j] z % 2) * offset z j + (shortcut^[j] z % 2) * 2 ^ j

theorem shortcut_eq (z : ℕ) : 2 * shortcut z = 3 ^ (z % 2) * z + z % 2 := by
  unfold shortcut
  split
  · rename_i hz
    rw [hz, pow_zero, one_mul]
    omega
  · rw [show z % 2 = 1 by omega, pow_one]
    omega

theorem affine (z j : ℕ) : 2 ^ j * shortcut^[j] z = 3 ^ oddCount z j * z + offset z j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, shortcut_eq, oddCount_succ,
      pow_add, offset]
    calc
      _ = 3 ^ (shortcut^[j] z % 2) * (2 ^ j * shortcut^[j] z) +
          (shortcut^[j] z % 2) * 2 ^ j := by ring
      _ = _ := by rw [ih]; ring

private theorem shortcut_even (z : ℕ) : shortcut (2 * z) = z := by
  unfold shortcut
  split <;> omega

private theorem even_run (w d : ℕ) : shortcut^[d] (2 ^ d * w) = w ∧
    oddCount (2 ^ d * w) d = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcut_even,
      Nat.add_comm d 1, oddCount_add, oddCount_one, Function.iterate_one, shortcut_even]
    exact ⟨ih.1, by rw [ih.2]; omega⟩

variable {k : ℕ} {x a : ℕ → ℕ} {p q : ℤ}

private theorem next_index (C : Cycle k x a) {i : ℕ} (hi : i < k) :
    ∃ j < k, x (i + 1) = x j := by
  by_cases h : i + 1 < k
  · exact ⟨i + 1, h, rfl⟩
  · exact ⟨0, C.length_pos, by rw [show i + 1 = k by omega, C.closed]⟩

private theorem odd_step (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    {i : ℕ} (hi : i < k) :
    ∃ d, a i = d + 1 ∧ shortcut (x i) = 2 ^ d * x (i + 1) := by
  have he := C.step i hi
  have hx := ho i hi
  cases h : a i with
  | zero =>
    obtain ⟨j, hj, hw⟩ := next_index C hi
    rw [h, pow_zero, one_mul, hw] at he
    have := ho j hj
    omega
  | succ d =>
    refine ⟨d, rfl, ?_⟩
    rw [h, pow_succ', mul_assoc] at he
    rw [shortcut, hx, ite_eq_right (by decide)]
    omega

/-- The accelerated clock of the input cycle agrees with the shortcut iterates. -/
theorem on_clock (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1) :
    ∀ i ≤ k, shortcut^[clock i a] (x 0) = x i ∧ oddCount (x 0) (clock i a) = i := by
  intro i
  induction i with
  | zero => simp [clock]
  | succ i ih =>
    intro hi
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨d, hd, hs⟩ := odd_step C ho hi
    have he : clock (i + 1) a = clock i a + (d + 1) := by
      unfold clock
      rw [sum_range_succ, hd]
    rw [he, oddCount_add, Nat.add_comm (clock i a) (d + 1),
      Function.iterate_add_apply, h₁, h₂, Function.iterate_succ_apply, hs,
      Nat.add_comm d 1, oddCount_add, Function.iterate_one, hs, oddCount_one,
      ho i hi, (even_run (x (i + 1)) d).2, add_zero]
    exact ⟨(even_run _ _).1, rfl⟩

/-- Every shortcut date is a power of two times an odd departure. -/
theorem orbit_shape (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1) (t : ℕ) :
    ∃ i < k, ∃ d : ℕ, shortcut^[t] (x 0) = 2 ^ d * x i := by
  induction t with
  | zero => exact ⟨0, C.length_pos, 0, by simp⟩
  | succ t ih =>
    obtain ⟨i, hi, d, he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    cases d with
    | zero =>
      obtain ⟨j, hj, hw⟩ := next_index C hi
      obtain ⟨d, _, hs⟩ := odd_step C ho hi
      exact ⟨j, hj, d, by rw [pow_zero, one_mul, hs, hw]⟩
    | succ d =>
      exact ⟨i, hi, d, by rw [pow_succ', mul_assoc, shortcut_even]⟩

/-- Choose the last minimum in the first period. Later periods lie strictly above it. -/
theorem last_minimum {n : ℕ} (hn : 0 < n) (D : ℕ → ℤ)
    (hd : ∀ t, D t < D (t + n)) : ∃ s < n, ∀ t, s < t → D s < D t := by
  obtain ⟨u, hu, hm⟩ := exists_min_image (range n) D (nonempty_range_iff.mpr hn.ne')
  let A := (range n).filter (fun i => D i = D u)
  have ha : A.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨s, hs, hlast⟩ := exists_max_image A id ha
  obtain ⟨hsn, he⟩ := mem_filter.mp hs
  have hall : ∀ t, D s ≤ D t ∧ (s < t → D s < D t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < n
      · have hu' := hm t (mem_range.mpr ht)
        refine ⟨by omega, ?_⟩
        intro hst
        by_contra! h
        have hm' : t ∈ A := mem_filter.mpr ⟨mem_range.mpr ht, by omega⟩
        exact hst.not_ge (hlast t hm')
      · have hl := (ih (t - n) (by omega)).1.trans_lt (hd (t - n))
        rw [Nat.sub_add_cancel (by omega)] at hl
        exact ⟨hl.le, fun _ => hl⟩
  exact ⟨s, mem_range.mp hsn, fun t => (hall t).2⟩

/-- Strictly positive drift selects a single odd departure that works for every
nonempty shortcut prefix, including prefixes spanning multiple circuits. -/
theorem prefix_witness (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hf : ∀ i < k, 2 ^ 48 ≤ x i) (H : ℕ → ℤ)
    (hhalf : ∀ t : ℕ, 2 ^ 48 ≤ t → H t + q ≤ H (2 * t))
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ i < k, (∀ j : ℕ, 2 ^ 48 ≤ shortcut^[j] (x i)) ∧
      ∀ j : ℕ, 0 < j → H (x i) + 1 + p * (oddCount (x i) j : ℤ) ≤
        H (shortcut^[j] (x i)) + q * (j : ℤ) := by
  obtain ⟨he, hc⟩ := on_clock C ho k le_rfl
  rw [C.closed] at he
  have hn : 0 < clock k a := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, oddCount_zero] at hc
    exact C.length_pos.ne hc
  let D := fun t : ℕ => H (shortcut^[t] (x 0)) + q * (t : ℤ) - p * (oddCount (x 0) t : ℤ)
  have hd : ∀ t, D t < D (t + clock k a) := by
    intro t
    unfold D
    rw [Function.iterate_add_apply, he, Nat.add_comm t (clock k a), oddCount_add, he,
      hc, Nat.cast_add, Nat.cast_add]
    linarith only [h]
  obtain ⟨s, _, hm⟩ := last_minimum hn D hd
  have hp : ∀ j : ℕ, 0 < j → H (shortcut^[s] (x 0)) + 1 +
      p * (oddCount (shortcut^[s] (x 0)) j : ℤ) ≤
      H (shortcut^[j] (shortcut^[s] (x 0))) + q * (j : ℤ) := by
    intro j hj
    have hl := Int.add_one_le_iff.mpr (hm (s + j) (by omega))
    unfold D at hl
    rw [oddCount_add, Nat.add_comm s j, Function.iterate_add_apply,
      Nat.cast_add, Nat.cast_add] at hl
    linarith only [hl]
  have hstay : ∀ j : ℕ, 2 ^ 48 ≤ shortcut^[j] (shortcut^[s] (x 0)) := by
    intro j
    obtain ⟨i, hi, d, hw⟩ := orbit_shape C ho (j + s)
    rw [← Function.iterate_add_apply, hw]
    exact (hf i hi).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨i, hi, d, hw⟩ := orbit_shape C ho s
  rw [hw] at hp hstay
  cases d with
  | zero =>
    rw [pow_zero, one_mul] at hp hstay
    exact ⟨i, hi, hstay, hp⟩
  | succ d =>
    have ht := hhalf (2 ^ d * x i) ((hf i hi).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have hh := hp 1 (by decide)
    rw [pow_succ', mul_assoc, oddCount_one, show 2 * (2 ^ d * x i) % 2 = 0 by omega,
      Nat.cast_zero, mul_zero, Function.iterate_one, shortcut_even, Nat.cast_one, mul_one] at hh
    omega

#print axioms prefix_witness
#print axioms affine
end Winding.Shift
