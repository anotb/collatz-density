import LowerMath

/-!
# Integer grid and offsets

The grid certificate uses integer inequalities only. A row supplies a
single rounded numerator u, shared by the 51 dyadic scales of the row.
Its normalized value u/2^127 overestimates the exact grid factor by at
most 64 units in its last place.
-/

namespace Winding.Lower
open Real

def qn : ℕ := 52449289519716
theorem Qeq : Q = (qn : ℤ) := by decide
theorem qpos : 0 < qn := by decide

def Encloses (r u : ℕ) : Prop :=
  (u - 64) ^ qn ≤ (2 : ℕ) ^ (127 * qn + r) ∧ 2 ^ (127 * qn + r) ≤ u ^ qn

/-- A right shift by 23+d leaves seven fractional bits. -/
def scaled (u d : ℕ) : ℕ := u / 2 ^ (23 + d)
def slots (d : ℕ) : ℕ := if d = 0 then 7 else if d = 1 then 5 else
  if d = 2 then 3 else if d = 3 then 2 else 1

def zn (d : ℕ) : ℕ := if d = 0 then 35 * (2 ^ 100 - 2) else 35
def zd (d : ℕ) : ℕ := if d = 0 then 6 * (2 ^ 100 - 35) else 2 ^ (d + 2)
noncomputable def Z (d : ℕ) : ℝ := (zn d : ℝ) / zd d

theorem zd_pos (d : ℕ) : 0 < zd d := by
  unfold zd
  split
  · decide
  · positivity

theorem Zpos (d : ℕ) : 0 ≤ Z d := by unfold Z; positivity

theorem grid_range {r : ℕ} (hr : r < qn) :
    1 ≤ grid Q r ∧ grid Q r < 2 := by
  have hq := Qreal
  have h : (r : ℝ) < Q := by rw [Qeq]; exact_mod_cast hr
  unfold grid
  rw [Int.cast_natCast]
  exact ⟨one_le_rpow (by norm_num) (by positivity),
    (rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      ((div_lt_one hq).mpr h)).trans_eq (rpow_one _)⟩

private theorem grid_power {q : ℕ} (hq : 0 < q) (r : ℕ) :
    ((2 : ℝ) ^ 127 * grid q r) ^ q = 2 ^ (127 * q + r) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold grid
  rw [mul_pow, ← pow_mul, Int.cast_natCast, Int.cast_natCast,
    ← rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ hqr.ne', rpow_natCast, pow_add]

theorem grid_enclosure {r u : ℕ} (h : Encloses r u) :
    (2 : ℝ) ^ 127 * grid Q r ≤ u ∧ (u : ℝ) ≤ 2 ^ 127 * grid Q r + 64 := by
  have pow := grid_power qpos r
  rw [← Qeq] at pow
  have hg : 0 < grid Q r := rpow_pos_of_pos (by norm_num) _
  have h₁ : (((u - 64 : ℕ) : ℝ)) ^ qn ≤ ((2 : ℝ) ^ 127 * grid Q r) ^ qn := by
    rw [pow]
    exact_mod_cast h.1
  have h₂ : ((2 : ℝ) ^ 127 * grid Q r) ^ qn ≤ (u : ℝ) ^ qn := by
    rw [pow]
    exact_mod_cast h.2
  have hh := le_of_pow_le_pow_left₀ qpos.ne' (by positivity) h₁
  exact ⟨le_of_pow_le_pow_left₀ qpos.ne' (by positivity) h₂,
    (show (u : ℝ) ≤ ((u - 64 : ℕ) : ℝ) + 64 by
      exact_mod_cast (show u ≤ u - 64 + 64 by omega)).trans (add_le_add_left hh 64)⟩

/-- The real endpoints used for the mathematical reduction enclose
the exact integer shift, including equality at the lower endpoint. -/
theorem scaled_bounds {r u d b : ℕ} {W : ℝ} (h : Encloses r u)
    (hw : W = 2 ^ b * grid Q r) (hb : b + d = 97) :
    (scaled u d : ℝ) ≤ 128 * (W + eps) ∧ 128 * W < (scaled u d : ℝ) + 1 := by
  obtain ⟨hl, hu⟩ := grid_enclosure h
  have hp : 0 < (2 : ℝ) ^ (23 + d) := by positivity
  have he : 128 * W * 2 ^ (23 + d) = 2 ^ 127 * grid Q r := by
    rw [hw, show (128 : ℝ) = 2 ^ 7 by norm_num]
    calc
      _ = (2 : ℝ) ^ 7 * 2 ^ b * 2 ^ (23 + d) * grid Q r := by ring
      _ = _ := by rw [← pow_add, ← pow_add, show 7 + b + (23 + d) = 127 by omega]
  have herr : (64 : ℝ) ≤ 128 * eps * 2 ^ (23 + d) := by
    have hm : (2 : ℝ) ^ 23 ≤ 2 ^ (23 + d) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold eps
    linarith only [hm]
  have hdown : (scaled u d : ℝ) * 2 ^ (23 + d) ≤ u := by
    unfold scaled
    exact_mod_cast Nat.div_mul_le_self u (2 ^ (23 + d))
  have hup : (u : ℝ) < ((scaled u d : ℝ) + 1) * 2 ^ (23 + d) := by
    unfold scaled
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ u (by positivity : 0 < 2 ^ (23 + d))
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [he, herr, hu, hdown]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    linarith only [he, hl, hup]

theorem Z_bounds {d b r : ℕ} {W : ℝ} (hr : r < qn)
    (hw : W = 2 ^ b * grid Q r) (hb : b + d = 97)
    (hw' : W ≤ (2 ^ 100 - 2) / (6 * (1 - G))) :
    G * W ≤ Z d ∧ Z d ≤ 35 / 2 ^ (d + 2) := by
  by_cases hd : d = 0
  · subst d
    norm_num [G, Z, zn, zd] at hw' ⊢
    linarith only [hw']
  · simp only [Z, zn, zd, ite_eq_right hd, Nat.cast_ofNat, Nat.cast_pow]
    refine ⟨?_, le_rfl⟩
    have h := mul_le_mul_of_nonneg_left (grid_range hr).2.le
      (by positivity : 0 ≤ (2 : ℝ) ^ b)
    rw [hw]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ G * (2 ^ b * 2) * 2 ^ (d + 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h Gpos.le) (by positivity)
      _ = 35 := by
        rw [mul_assoc G, ← pow_succ, ← pow_add, show b + 1 + (d + 2) = 100 by omega]
        norm_num [G]

theorem slot_bound (d : ℕ) : 1 / 3 + Z d + eps < slots d := by
  by_cases h : d < 4
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num [Z, zn, zd, eps, slots]
  · have h0 : d ≠ 0 := by omega
    have hm : (2 : ℝ) ^ 6 ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have ht := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 35) (by norm_num) hm
    simp only [Z, zn, zd, slots, ite_eq_right h0, ite_eq_right (show d ≠ 1 by omega),
      ite_eq_right (show d ≠ 2 by omega), ite_eq_right (show d ≠ 3 by omega),
      Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one]
    unfold eps
    linarith only [ht]

#print axioms grid_enclosure
#print axioms scaled_bounds
#print axioms Z_bounds
#print axioms slot_bound
end Winding.Lower

namespace Winding.Lower

/-- The integer offset is subtracted from the whole part of the grid point.
The price f retains the seven fractional bits. -/
def selectY (u d e : ℕ) : ℕ := scaled u d / 128 - e
def cost (u d e : ℕ) : ℕ := scaled u d % 128 + 128 * e

theorem rounded_witness {z y r u d b : ℕ} (hz : z = 2 * y + 1) (hy : 0 < y)
    (rise : Rising z) (high : ∀ j, 2 ^ 48 ≤ shortcut^[j] z)
    (h : Encloses r u) (hw : edge z = 2 ^ b * grid Q r) (hb : b + d = 97)
    (hZ : G * edge z ≤ Z d) :
    ∃ e < slots d, selectY u d e = y ∧
      (cost u d e : ℝ) ≤ 128 * (edge z - y + eps) ∧
      (cost u d e : ℝ) ≤ 128 * (((y % 2 : ℕ) : ℝ) / 3 + Z d + eps) := by
  obtain ⟨hu, hl⟩ := scaled_bounds h hw hb
  have hm : 128 * y ≤ scaled u d := by
    have ht : (128 : ℝ) * y < (scaled u d : ℝ) + 1 := by
      linarith only [hl, edge_lt hz hy]
    have : 128 * y < scaled u d + 1 := by exact_mod_cast ht
    omega
  let e := scaled u d / 128 - y
  have hf : cost u d e + 128 * y = scaled u d := by
    unfold cost e
    omega
  have hf' : (cost u d e : ℝ) + 128 * y = scaled u d := by exact_mod_cast hf
  have h₁ : (cost u d e : ℝ) ≤ 128 * (edge z - y + eps) := by linarith only [hu, hf']
  have h₂ : (cost u d e : ℝ) ≤ 128 * (((y % 2 : ℕ) : ℝ) / 3 + Z d + eps) := by
    linarith only [h₁, edge_gap hz rise high, hZ]
  have h₃ : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
  have h₄ : (cost u d e : ℝ) < 128 * slots d := by linarith only [h₂, h₃, slot_bound d]
  have h₅ : cost u d e < 128 * slots d := by exact_mod_cast h₄
  refine ⟨e, ?_, ?_, h₁, h₂⟩
  · unfold cost at h₅
    omega
  · unfold selectY e
    omega

theorem slots_total : ∑ d ∈ Finset.range 51, slots d = 64 := by decide +kernel

#print axioms rounded_witness
#print axioms slots_total
end Winding.Lower
