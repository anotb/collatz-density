import ShiftRound

/-!
# Integer credit at twelve-step boundaries

A single threshold comparison tests the twelve prefixes of the current
word. Natural-number truncation on the integer state preserves the tested
prefixes whenever there are enough low bits left.
-/

namespace Winding.Shift
open Finset

/-- Weak tests include equality, as in the device credit table. -/
def Credit (limit z w J : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ J → limit * 2 ^ j ≤ coeff z j * w + 2048 * offset z j

/-- The maximum of the positive ceiling thresholds for a 12-bit word. -/
def creditThreshold (limit r : ℕ) : ℕ :=
  (range 12).sup fun i =>
    let p := coeff r (i + 1)
    let d := limit * 2 ^ (i + 1) - 2048 * offset r (i + 1)
    (d + p - 1) / p

def nextZ (z : ℕ) : ℕ :=
  coeff (z % 4096) 12 * (z / 4096) + shortcut^[12] (z % 4096)

def nextW (z w : ℕ) : ℕ :=
  (coeff (z % 4096) 12 * w + 2048 * offset (z % 4096) 12 + 4095) / 4096

/-- A guard exit retains the original candidate. -/
def CreditKeep (limit z w : ℕ) : ℕ → Prop
  | 0 => True
  | N + 1 => creditThreshold limit (z % 4096) ≤ w ∧
      (2 ^ 43 ≤ w ∨ CreditKeep limit (nextZ z) (nextW z w) N)

/-- Integer states can be truncated to 64 bits when at most five blocks
remain and to 128 bits otherwise. -/
def reducedJump (z N : ℕ) : ℕ :=
  if N < 5 then nextZ (z % 2 ^ 64) % 2 ^ 64 else nextZ z % 2 ^ 128

def DeviceKeep (limit z w : ℕ) : ℕ → Prop
  | 0 => True
  | N + 1 => creditThreshold limit (z % 4096) ≤ w ∧
      (2 ^ 43 ≤ w ∨ DeviceKeep limit (reducedJump z N)
        (nextW z w) N)

variable {limit z w f J N : ℕ} {Y : ℝ}

theorem credit_initial (hs : Survives z Y J) (hf : f ≤ 53)
    (hd : (f : ℝ) - 1 / 256 ≤ 128 * delta z Y) :
    Credit 3072 z (initial f) J := by
  have h := (initial_bound hf hd).2
  intro j hj hJ
  have he : (3072 : ℝ) * 2 ^ j < (coeff z j : ℝ) * initial f + 2048 * offset z j := by
    linarith only [hs j hj hJ, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (coeff z j))]
  exact_mod_cast he.le

theorem credit_pass (hc : Credit limit z w J) (hJ : 12 ≤ J) :
    creditThreshold limit (z % 4096) ≤ w := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hi' := mem_range.mp hi
  have hs := hc (i + 1) (by omega) (by omega)
  obtain ⟨hp, he⟩ := residue z 12 (i + 1) hi'
  rw [hp, he, mul_comm (coeff _ _) w] at hs
  have hpos := coeff_pos (z % 4096) (i + 1)
  change limit * 2 ^ (i + 1) ≤
    w * coeff (z % 4096) (i + 1) + 2048 * offset (z % 4096) (i + 1) at hs
  dsimp only
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hpos).mpr
  rw [Nat.succ_mul w]
  omega

theorem nextZ_eq (z : ℕ) : nextZ z = shortcut^[12] z := (jump z 12).symm

theorem nextW_encloses (z w : ℕ) :
    coeff z 12 * w + 2048 * offset z 12 ≤ 4096 * nextW z w := by
  obtain ⟨hc, he⟩ := residue z 12 12 le_rfl
  rw [hc, he]
  norm_num only [show (2 : ℕ) ^ 12 = 4096 by decide, nextW]
  omega

theorem credit_step (hc : Credit limit z w J) :
    Credit limit (nextZ z) (nextW z w) (J - 12) := by
  intro j hj hJ
  have hs := hc (12 + j) (by omega) (by omega)
  rw [coeff_add, offset_add, pow_add] at hs
  rw [nextZ_eq]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4096)
  calc
    _ = limit * (2 ^ 12 * 2 ^ j) := by ring
    _ ≤ _ := hs
    _ = coeff (shortcut^[12] z) j * (coeff z 12 * w + 2048 * offset z 12) +
        4096 * 2048 * offset (shortcut^[12] z) j := by ring
    _ ≤ coeff (shortcut^[12] z) j * (4096 * nextW z w) +
        4096 * 2048 * offset (shortcut^[12] z) j :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (nextW_encloses z w)) le_rfl
    _ = _ := by ring

theorem credit_trim {b K : ℕ} (hc : Credit limit z w J) (hK : K ≤ J) (hb : K ≤ b) :
    Credit limit (z % 2 ^ b) w K := by
  intro j hj h
  obtain ⟨hp, he⟩ := residue z b j (h.trans hb)
  rw [← hp, ← he]
  exact hc j hj (h.trans hK)

theorem credit_keep (hc : Credit limit z w J) (hN : 12 * N ≤ J) :
    CreditKeep limit z w N := by
  induction N generalizing z w J with
  | zero => trivial
  | succ N ih =>
    rw [Nat.mul_succ] at hN
    exact ⟨credit_pass hc (by omega), Or.inr (ih (credit_step hc) (by omega))⟩

theorem device_keep (hc : Credit limit z w J) (hN : 12 * N ≤ J) (hn : N ≤ 10) :
    DeviceKeep limit z w N := by
  induction N generalizing z w J with
  | zero => trivial
  | succ N ih =>
    rw [Nat.mul_succ] at hN
    refine ⟨credit_pass hc (by omega), Or.inr ?_⟩
    apply ih (J := 12 * N) _ le_rfl (by omega)
    unfold reducedJump
    split
    · have hh : nextW (z % 2 ^ 64) w = nextW z w := by
        unfold nextW
        rw [Nat.mod_mod_of_dvd z (by decide : 4096 ∣ 2 ^ 64)]
      rw [← hh]
      have ht := credit_trim (b := 64) (K := 12 * N + 12) hc hN (by omega)
      exact credit_trim (credit_step ht) (by omega) (by omega)
    · exact credit_trim (credit_step hc) (by omega) (by omega)

#print axioms credit_initial
#print axioms credit_pass
#print axioms credit_keep
#print axioms device_keep
end Winding.Shift
