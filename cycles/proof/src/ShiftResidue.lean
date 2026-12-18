import ShiftCandidate

/-!
# Exact shortcut words on residue classes

Only the low n bits of the initial value affect the first n parities.
The affine coefficients compose at any split point.
-/

namespace Winding.Shift

theorem coeff_add (z n t : ℕ) :
    coeff z (n + t) = coeff z n * coeff (shortcut^[n] z) t := by
  unfold coeff
  rw [oddCount_add, pow_add]

theorem offset_add (z n t : ℕ) :
    offset z (n + t) = coeff (shortcut^[n] z) t * offset z n +
      2 ^ n * offset (shortcut^[n] z) t := by
  induction t with
  | zero => simp [coeff, offset]
  | succ t ih =>
    rw [← Nat.add_assoc, offset, Nat.add_comm n t, Function.iterate_add_apply,
      Nat.add_comm t n, ih, offset]
    unfold coeff
    rw [oddCount_succ, pow_add, pow_add]
    ring

private theorem lift_value (r u n t : ℕ) (ht : t ≤ n)
    (hc : oddCount (2 ^ n * u + r) t = oddCount r t)
    (he : offset (2 ^ n * u + r) t = offset r t) :
    shortcut^[t] (2 ^ n * u + r) =
      coeff r t * 2 ^ (n - t) * u + shortcut^[t] r := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ t)
  calc
    _ = 3 ^ oddCount r t * (2 ^ n * u + r) + offset r t := by rw [affine, hc, he]
    _ = 3 ^ oddCount r t * (2 ^ t * 2 ^ (n - t)) * u +
        (3 ^ oddCount r t * r + offset r t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
      ring
    _ = _ := by rw [← affine]; unfold coeff; ring

private theorem lift_word (r u n t : ℕ) (ht : t ≤ n) :
    oddCount (2 ^ n * u + r) t = oddCount r t ∧
      offset (2 ^ n * u + r) t = offset r t := by
  induction t with
  | zero => simp [offset]
  | succ t ih =>
    obtain ⟨hc, he⟩ := ih (by omega)
    have hp : shortcut^[t] (2 ^ n * u + r) % 2 = shortcut^[t] r % 2 := by
      rw [lift_value r u n t (by omega) hc he, show n - t = n - (t + 1) + 1 by omega,
        pow_succ, show coeff r t * (2 ^ (n - (t + 1)) * 2) * u =
          2 * (coeff r t * 2 ^ (n - (t + 1)) * u) by ring]
      omega
    rw [oddCount_succ, oddCount_succ, offset, offset, hc, he, hp]
    exact ⟨rfl, rfl⟩

theorem residue (z n t : ℕ) (ht : t ≤ n) :
    coeff z t = coeff (z % 2 ^ n) t ∧ offset z t = offset (z % 2 ^ n) t := by
  obtain ⟨hc, he⟩ := lift_word (z % 2 ^ n) (z / 2 ^ n) n t ht
  rw [Nat.div_add_mod] at hc he
  exact ⟨congrArg (fun j : ℕ => 3 ^ j) hc, he⟩

/-- The exact integer jump represented by a lookup row. -/
theorem jump (z n : ℕ) :
    shortcut^[n] z = coeff (z % 2 ^ n) n * (z / 2 ^ n) + shortcut^[n] (z % 2 ^ n) := by
  obtain ⟨hc, he⟩ := lift_word (z % 2 ^ n) (z / 2 ^ n) n n le_rfl
  have hw := lift_value (z % 2 ^ n) (z / 2 ^ n) n n le_rfl hc he
  rw [Nat.div_add_mod, Nat.sub_self, pow_zero, mul_one] at hw
  exact hw

/-- Recover the additive constant from the two integer fields in the jump row. -/
theorem recover_offset (r n : ℕ) :
    2 ^ n * shortcut^[n] r - coeff r n * r = offset r n := by
  unfold coeff
  rw [affine, Nat.add_sub_cancel_left]

/-- For z = 4u + 3 the first table is indexed by u modulo 2^(L-2). -/
theorem first_index (u L : ℕ) (hL : 2 ≤ L) :
    (4 * u + 3) % 2 ^ L = 4 * (u % 2 ^ (L - 2)) + 3 := by
  have hh : 2 ^ L = 4 * 2 ^ (L - 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hL, pow_add]
    rfl
  let d := 2 ^ (L - 2)
  have hm := Nat.mod_lt u (by positivity : 0 < d)
  have he : 4 * u + 3 = (4 * (u % d) + 3) + 4 * d * (u / d) := by
    have h := Nat.div_add_mod u d
    linarith
  rw [hh, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 4 * (u % d) + 3 < 4 * d by omega)]

#print axioms residue
#print axioms jump
#print axioms first_index
end Winding.Shift
