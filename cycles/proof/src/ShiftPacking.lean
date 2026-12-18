import ShiftScan

/-!
# Arithmetic bounds for the packed shifted scan

These are statements about the integer fields, shifts, and capacities.
The compiled device instructions and the execution of the scan remain external.
-/

namespace Winding.Shift
open Finset

theorem word_bounds (z j : ℕ) :
    coeff z j ≤ 3 ^ j ∧ offset z j + 2 ^ j ≤ 3 ^ j := by
  induction j with
  | zero => simp [coeff, offset]
  | succ j ih =>
    unfold coeff at *
    rw [oddCount_succ, pow_add, offset, pow_succ 2, pow_succ 3]
    have h : shortcut^[j] z % 2 = 0 ∨ shortcut^[j] z % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;> norm_num <;> omega

/-- The 12-step multiplier, image and threshold fit their 20, 20 and 24 bit fields. -/
theorem jump_fields {r limit : ℕ} (hr : r < 4096) (hl : limit ≤ 3072) :
    coeff r 12 < 2 ^ 20 ∧ shortcut^[12] r < 2 ^ 20 ∧
    creditThreshold limit r < 2 ^ 24 ∧ offset r 12 ≤ 527345 := by
  obtain ⟨hp, hc⟩ := word_bounds r 12
  have hd := affine r 12
  change 2 ^ 12 * shortcut^[12] r = coeff r 12 * r + offset r 12 at hd
  have hm := Nat.mul_le_mul_right r hp
  have ht : creditThreshold limit r ≤ 3072 * 4096 := by
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hi' := mem_range.mp hi
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ 12 by omega)
    have hprod := Nat.mul_le_mul hl hh
    have hpos := coeff_pos r (i + 1)
    dsimp only
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    omega
  omega

/-- Below the guard the entire numerator of the rounded update fits in 64 bits. -/
theorem update_fits {r w : ℕ} (hw : w < 2 ^ 43) :
    coeff r 12 * w + 2048 * offset r 12 + 4095 < 2 ^ 64 := by
  obtain ⟨hp, hc⟩ := word_bounds r 12
  have hm := Nat.mul_le_mul_right w hp
  omega

/-- No 64-bit overflow in the affine front test through 24 steps. -/
theorem front_fits {z j : ℕ} (hj : j ≤ 24) :
    256 * (96 * coeff z j + 64 * offset z j) + coeff z j < 2 ^ 64 ∧
    256 * coeff z j < 2 ^ 64 ∧ 96 * 2 ^ j < 2 ^ 64 := by
  obtain ⟨hp, hc⟩ := word_bounds z j
  have hc' : offset z j ≤ 3 ^ j := (Nat.le_add_right _ _).trans hc
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  omega

/-- Each lower shift sees the same integer sample as an independent division.
The packed low word still contains all 14 bits read by the two masks. -/
theorem packed_sample {u B b : ℕ} (hf : 47 ≤ b) (hb : b < B) (hB : B ≤ 98) :
    let d := B - 1 - b
    let t := u / 2 ^ (121 - B)
    let y := u / 2 ^ (128 - B)
    d + 14 ≤ 64 ∧ (t % 2 ^ 64 / 2 ^ d) % 2 ^ 14 = sample u b % 2 ^ 14 ∧
      y / 2 ^ d = sample u b / 128 := by
  intro d t y
  have h : d + 14 ≤ 64 := by unfold d; omega
  have he : sample u b = t / 2 ^ d := by
    unfold t sample
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 121 - B + d = 120 - b by unfold d; omega]
  refine ⟨h, ?_, ?_⟩
  · have hh : 2 ^ d * 2 ^ 14 ∣ (2 : ℕ) ^ 64 := by
      rw [← pow_add]
      exact pow_dvd_pow 2 h
    rw [he, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd t hh,
      Nat.mod_mul_right_div_self]
  · unfold y sample
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (128 : ℕ) = 2 ^ 7 by decide,
      ← pow_add, ← pow_add]
    congr 2
    unfold d
    omega

def flags (t : ℕ) : Finset ℕ :=
  (range 51).filter fun d => mask15 (t / 2 ^ d % 256)

private theorem separated {t d : ℕ} (hd : d ∈ flags t) : d + 1 ∉ flags t := by
  intro he
  have h₁ := (mask15_table ⟨_, Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp hd).2
  have h₂ := (mask15_table ⟨_, Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp he).2
  have h := no_adjacent h₁.1 h₁.2
  change 96 ≤ t / 2 ^ (d + 1) % 256 ∧ t / 2 ^ (d + 1) % 256 ≤ 149 at h₂
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h₂
  exact h.elim (fun h' => h'.not_ge h₂.1) (fun h' => h'.not_ge h₂.2)

/-- The 51 possible octaves occupy at most 26 tickets per lane. -/
theorem ticket_bound (t : ℕ) : (flags t).card ≤ 26 := by
  change (flags t).card ≤ (range 26).card
  apply Finset.card_le_card_of_injOn (fun d => d / 2)
  · intro d hd
    have h := mem_range.mp (mem_filter.mp hd).1
    exact mem_range.mpr (show d / 2 < 26 by omega)
  · intro i hi j hj he
    change i / 2 = j / 2 at he
    rcases (show i = j ∨ i + 1 = j ∨ j + 1 = i by omega) with h | h | h
    · exact h
    · exact (separated hi (h.symm ▸ hj)).elim
    · exact (separated hj (h.symm ▸ hi)).elim

#print axioms jump_fields
#print axioms update_fits
#print axioms front_fits
#print axioms packed_sample
#print axioms ticket_bound
end Winding.Shift
