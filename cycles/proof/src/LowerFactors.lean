import LowerRound
import ShiftHeight

/-!
# Short integer certificates for the grid factors

A square-root chain bounds each of the three base factors. Products of
each pair of lower and upper bounds then certify all active entries of
the corresponding table. The certificate needs no enormous powers.
-/

namespace Winding.Lower
open Shift

def radix : ℕ := 65536
def fixed : ℕ := 2 ^ 256
def unitScale : ℕ := 2 ^ 127

def carry (r : ℕ) : ℕ := if 2 * r < qn then 1 else 2

/-- Read the exponent by binary doubling. At each stage the next
interval is for the doubled exponent reduced modulo the denominator. -/
def Roots : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, l, h => l = fixed ∧ h = 2 * fixed
  | n+1, r, l, h =>
    ∃ a ≤ 2 * fixed, ∃ b ≤ 2 * fixed, Roots n (2*r % qn) a b ∧
      l^2 ≤ carry r * fixed * a ∧ carry r * fixed * b ≤ h^2

/-- Use the same two base bounds a,b down one table column. -/
def Ladder (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, l, h => l = fixed ∧ h = fixed
  | n+1, l, h => ∃ u ≤ 2 * fixed, ∃ v ≤ 2 * fixed,
    Ladder a b n u v ∧ fixed * l ≤ a * u ∧ b * v ≤ fixed * h

abbrev Factors := ℕ → ℕ → ℕ

/-- Only the active cells of three columns need certificates. -/
def TableValid (A : Factors) : Prop :=
  ∀ c < 3, ∃ a ≤ 2 * fixed, ∃ b ≤ 2 * fixed, Roots 256 (radix ^ c) a b ∧
    ∀ j < radix, j * radix ^ c < qn →
    ∃ l ≤ 2 * fixed, ∃ h ≤ 2 * fixed, Ladder a b j l h ∧
      A c j * fixed ≤ unitScale * l ∧ unitScale * h ≤ (A c j + 2) * fixed

private theorem doubled {r : ℕ} (hr : r < qn) :
    (grid Q r) ^ 2 = (carry r : ℝ) * grid Q ((2 * r % qn : ℕ) : ℤ) := by
  rw [sq, ← grid_mul]
  by_cases h : 2 * r < qn
  · rw [Nat.mod_eq_of_lt h, carry, ite_eq_left h, Nat.cast_one, one_mul]
    congr 1
    omega
  · have he : (r : ℤ) + r = Q + ((2 * r % qn : ℕ) : ℤ) := by
      rw [Qeq]
      have hm : 2 * r % qn = 2 * r - qn := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [he, grid_mul, grid_q Qpos, carry, ite_eq_right h, Nat.cast_ofNat]

theorem root_bounds {n r l h : ℕ} (hr : r < qn) (hc : Roots n r l h) :
    (l : ℝ) ≤ fixed * grid Q r ∧ (fixed : ℝ) * grid Q r ≤ h := by
  have hg := grid_pos Q r
  induction n generalizing r l h with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨hlo, hhi⟩ := grid_range hr
    push_cast
    constructor
    · simpa using mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) fixed)
    · simpa only [mul_comm (fixed : ℝ) 2] using
        mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg (α := ℝ) fixed)
  | succ n ih =>
    obtain ⟨a, _, b, _, hprev, hl, hu⟩ := hc
    have hrem := Nat.mod_lt (2 * r) qpos
    obtain ⟨ha, hb⟩ := ih hrem hprev (grid_pos Q _)
    have hcarry : (0 : ℝ) ≤ carry r * fixed := by positivity
    have hl' : (l : ℝ)^2 ≤ (carry r : ℝ) * fixed * a := by exact_mod_cast hl
    have hu' : (carry r : ℝ) * fixed * b ≤ (h : ℝ)^2 := by exact_mod_cast hu
    constructor
    · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, doubled hr]
      linarith only [hl', mul_le_mul_of_nonneg_left ha hcarry]
    · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, doubled hr]
      linarith only [hu', mul_le_mul_of_nonneg_left hb hcarry]

theorem ladder_bounds {a b j l h t : ℕ}
    (ha : (a : ℝ) ≤ fixed * grid Q t) (hb : (fixed : ℝ) * grid Q t ≤ b)
    (hs : Ladder a b j l h) :
    (l : ℝ) ≤ fixed * grid Q ((j * t : ℕ) : ℤ) ∧
      (fixed : ℝ) * grid Q ((j * t : ℕ) : ℤ) ≤ h := by
  have hf : 0 < (fixed : ℝ) := by exact_mod_cast (show 0 < fixed by decide)
  have ht := grid_pos Q t
  induction j generalizing l h with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hs
    simp [grid]
  | succ j ih =>
    obtain ⟨u, _, v, _, hprev, hlo, hhi⟩ := hs
    obtain ⟨hu, hv⟩ := ih hprev
    have hg := grid_pos Q ((j * t : ℕ) : ℤ)
    have hl : (fixed : ℝ) * l ≤ (a : ℝ) * u := by exact_mod_cast hlo
    have hh : (b : ℝ) * v ≤ (fixed : ℝ) * h := by exact_mod_cast hhi
    rw [Nat.succ_mul, Nat.cast_add, grid_mul]
    constructor
    · apply (mul_le_mul_iff_right₀ hf).mp
      linarith only [hl, mul_le_mul ha hu (by positivity) (by positivity)]
    · apply (mul_le_mul_iff_right₀ hf).mp
      linarith only [hh, mul_le_mul hb hv (by positivity) (by positivity)]

theorem factor_bounds {A : Factors} (h : TableValid A) {c j : ℕ}
    (hc : c < 3) (hj : j < radix) (hjt : j * radix ^ c < qn) :
    (A c j : ℝ) ≤ unitScale * grid Q ((j * radix ^ c : ℕ) : ℤ) ∧
      (unitScale : ℝ) * grid Q ((j * radix ^ c : ℕ) : ℤ) ≤ (A c j : ℝ) + 2 := by
  have ht : radix ^ c < qn := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < radix) (by omega : c ≤ 2))
    (by decide : radix ^ 2 < qn)
  obtain ⟨a, _, b, _, hroot, hcol⟩ := h c hc
  obtain ⟨l, _, u, _, hlad, hl, hu⟩ := hcol j hj hjt
  obtain ⟨ha, hb⟩ := root_bounds ht hroot
  obtain ⟨hlo, hhi⟩ := ladder_bounds ha hb hlad
  have hf : 0 < (fixed : ℝ) := by exact_mod_cast (show 0 < fixed by decide)
  have hl' : (A c j : ℝ) * fixed ≤ (unitScale : ℝ) * l := by exact_mod_cast hl
  have hu' : (unitScale : ℝ) * u ≤ ((A c j : ℝ) + 2) * fixed := by exact_mod_cast hu
  have hs := Nat.cast_nonneg (α := ℝ) unitScale
  constructor
  · apply (mul_le_mul_iff_left₀ hf).mp
    linarith only [hl', mul_le_mul_of_nonneg_left hlo hs]
  · apply (mul_le_mul_iff_left₀ hf).mp
    linarith only [hu', mul_le_mul_of_nonneg_left hhi hs]

#print axioms root_bounds
#print axioms ladder_bounds
#print axioms factor_bounds
end Winding.Lower
