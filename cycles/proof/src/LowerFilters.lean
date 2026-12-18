import LowerRound

/-!
# The forward filters

The front and credit inequalities are written without a signed offset,
so the exact tests use only natural numbers. The scaled virtual
trajectory has the parities of the candidate, not of the credit.
-/
namespace Winding.Lower
open Shift

/-- Exact test on the price, including the parity of y. -/
def Choice (d y f : ℕ) : Prop :=
  if d < 15 then
    f * (3 * zd d * 2 ^ 18) ≤
      128 * (y % 2 * zd d * 2 ^ 18 + 3 * zn d * 2 ^ 18 + 3 * zd d)
  else f ≤ 42 * (y % 2)

/-- Outward rounding of the first sixteen step allowance. -/
def permit (d : ℕ) : ℕ :=
  if d < 15 then
    (128 * (16 * zn d * 2 ^ 18 + zd d) + zd d * 2 ^ 18 - 1) / (zd d * 2 ^ 18)
  else 1

def upfront (d : ℕ) : ℕ := 2050 + (4096 * 96 * 35) / 2 ^ (d + 2)
def credit (d f : ℕ) : ℕ := upfront d - 32 * f

/-- The price floor is clipped at -128. -/
def Front (d f z : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 16 →
    f + 128 ≤ permit d ∨
    f * 3 ^ oddCount z j + 64 * 2 ^ j ≤
      64 * (3 ^ oddCount z j + offset z j) + permit d * 3 ^ oddCount z j

def Peak (d z : ℕ) : Prop :=
  ∀ j : ℕ, j < 16 → shortcut^[j] z % 2 = 1 →
    3 ^ oddCount z (j + 1) ≤ 2 ^ (j + 2 + d)

def Virtual (d f z : ℕ) : Prop :=
  32 * f ≤ upfront d ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 96 →
    2048 * 2 ^ j ≤ 3 ^ oddCount z j * credit d f + 2048 * offset z j

private theorem tiny {d : ℕ} (hd : 15 ≤ d) :
    Z d ≤ 35 / 2 ^ 17 := by
  have hm : (2 : ℝ) ^ 17 ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [Z, zn, zd, ite_eq_right (show d ≠ 0 by omega), Nat.cast_ofNat, Nat.cast_pow]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm

theorem choice_test {d y f : ℕ}
    (hf : (f : ℝ) ≤ 128 * (((y % 2 : ℕ) : ℝ) / 3 + Z d + eps)) : Choice d y f := by
  unfold Choice
  split
  · have hd : (0 : ℝ) < zd d := by exact_mod_cast zd_pos d
    unfold Z eps at hf
    have h₁ : (f : ℝ) * (3 * zd d * 2 ^ 18) ≤
        128 * (((y % 2 : ℕ) : ℝ) * zd d * 2 ^ 18 + 3 * (zn d : ℝ) * 2 ^ 18 + 3 * zd d) := by
      field_simp at hf
      linarith only [hf]
    exact_mod_cast h₁
  · rename_i hd
    have hu := tiny (show 15 ≤ d by omega)
    have hmod : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
    have h₁ : (f : ℝ) < 42 * ((y % 2 : ℕ) : ℝ) + 1 := by
      unfold eps at hf
      linarith only [hf, hu, hmod]
    have : f < 42 * (y % 2) + 1 := by exact_mod_cast h₁
    omega

private theorem div_up (a b : ℕ) (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  omega

theorem permit_bound (d : ℕ) : 128 * (16 * Z d + eps) ≤ (permit d : ℝ) := by
  by_cases hd : d < 15
  · have hp : (0 : ℝ) < zd d := by exact_mod_cast zd_pos d
    have hh : 128 * (16 * (zn d : ℝ) * 2 ^ 18 + zd d) ≤
        (permit d : ℝ) * (zd d * 2 ^ 18) := by
      have hx : 128 * (16 * zn d * 2 ^ 18 + zd d) ≤ permit d * (zd d * 2 ^ 18) := by
        rw [permit, ite_eq_left hd]
        exact div_up _ _ (Nat.mul_pos (zd_pos _) (by positivity))
      exact_mod_cast hx
    unfold eps Z
    field_simp
    linarith only [hh]
  · rw [permit, ite_eq_right hd, Nat.cast_one]
    unfold eps
    linarith only [tiny (show 15 ≤ d by omega)]

theorem upfront_bound {d : ℕ} (hz : Z d ≤ 35 / 2 ^ (d + 2)) :
    2048 + 4096 * (96 * Z d + eps) ≤ (upfront d : ℝ) := by
  let k := (4096 * 96 * 35 : ℕ) / 2 ^ (d + 2)
  have ht : (4096 : ℝ) * 96 * 35 < 2 ^ (d + 2) * ((k : ℝ) + 1) := by
    unfold k
    exact_mod_cast Nat.lt_mul_div_succ (4096 * 96 * 35) (by positivity : 0 < 2 ^ (d + 2))
  have hq := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (d + 2))).mpr
    (by rw [mul_comm (↑k + 1 : ℝ)]; exact ht : (4096 : ℝ) * 96 * 35 < (↑k + 1) * 2 ^ (d + 2))
  change _ ≤ ((2050 + k : ℕ) : ℝ)
  push_cast
  unfold eps
  rw [mul_div_assoc] at hq
  linarith only [hq, hz]

theorem front_test {z y d f : ℕ} (hz : z = 2 * y + 1) (rise : Rising z)
    (high : ∀ j, 2 ^ 48 ≤ shortcut^[j] z) (hZ : G * edge z ≤ Z d)
    (hf : (f : ℝ) ≤ 128 * (edge z - y + eps)) : Front d f z := by
  intro j hj ht
  right
  have hp := price rise hj (high j) hz hf hZ
  have hm : (oddCount z j : ℝ) ≤ 16 := by exact_mod_cast (oddCount_le z j).trans ht
  have hh : 128 * (oddCount z j * Z d + eps) ≤ (permit d : ℝ) := by
    linarith only [permit_bound d, mul_le_mul_of_nonneg_right hm (Zpos d)]
  have hfinal := hp.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hh (by positivity)))
  exact_mod_cast hfinal

theorem virtual_test {z y d f : ℕ} (hz : z = 2 * y + 1) (rise : Rising z)
    (high : ∀ j, 2 ^ 48 ≤ shortcut^[j] z)
    (hZ : G * edge z ≤ Z d) (hZ' : Z d ≤ 35 / 2 ^ (d + 2))
    (hf : (f : ℝ) ≤ 128 * (edge z - y + eps))
    (hfirst : (f : ℝ) ≤ 128 * (((y % 2 : ℕ) : ℝ) / 3 + Z d + eps)) :
    Virtual d f z := by
  have hmod : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
  have hu := upfront_bound hZ'
  have h0 : (32 : ℝ) * f ≤ upfront d := by
    linarith only [hu, hfirst, hmod, Zpos d]
  have hn : 32 * f ≤ upfront d := by exact_mod_cast h0
  refine ⟨hn, ?_⟩
  intro j hj ht
  have hp := price rise hj (high j) hz hf hZ
  have hm : (oddCount z j : ℝ) ≤ 96 := by exact_mod_cast (oddCount_le z j).trans ht
  have hh : 2048 + 4096 * (oddCount z j * Z d + eps) ≤ (upfront d : ℝ) := by
    linarith only [hu, mul_le_mul_of_nonneg_right hm (Zpos d)]
  have hc : (credit d f : ℝ) = (upfront d : ℝ) - 32 * f := by
    rw [credit, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
  have hfinal : (2048 : ℝ) * 2 ^ j ≤ 3 ^ oddCount z j * credit d f + 2048 * offset z j := by
    rw [hc]
    linarith only [hp, mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (3 : ℝ) ^ oddCount z j)]
  exact_mod_cast hfinal

#print axioms choice_test
#print axioms permit_bound
#print axioms upfront_bound
#print axioms front_test
#print axioms virtual_test
end Winding.Lower

namespace Winding.Lower
open Shift

variable {k : ℕ} {x a : ℕ → ℕ}

private theorem odd_ceiling (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100) {i : ℕ} (hi : i < k)
    {j : ℕ} (hodd : shortcut^[j] (x i) % 2 = 1) :
    3 * shortcut^[j] (x i) + 1 ≤ 2 ^ 100 := by
  obtain ⟨w, hw, d, hd⟩ := orbit_shape C ho (j + clock i a)
  rw [Function.iterate_add_apply, (on_clock C ho i hi.le).1] at hd
  cases d with
  | zero => rw [hd, pow_zero, one_mul]; exact peak w hw
  | succ d => rw [hd, pow_succ', mul_assoc] at hodd; omega

theorem peak_test (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100) {i b d : ℕ} (hi : i < k)
    (hb : b + d = 97) (hd : d < 15) (hnear : 2 ^ (b + 1) ≤ x i + 12) :
    Peak d (x i) := by
  intro j hj hodd
  let m := 3 ^ oddCount (x i) (j + 1)
  have hp := odd_ceiling C ho peak hi hodd
  have hm : m * x i ≤ 2 ^ j * 2 ^ 100 := by
    have he := affine (x i) (j + 1)
    rw [pow_succ, mul_assoc, Function.iterate_succ_apply', shortcut_eq, hodd, pow_one] at he
    exact (Nat.le_add_right _ (offset (x i) (j + 1))).trans
      (he.ge.trans (Nat.mul_le_mul_left _ hp))
  have hbase : 2 ^ j * 2 ^ 100 = (2 : ℕ) ^ (j + 2 + d) * 2 ^ (b + 1) := by
    rw [← pow_add, ← pow_add, show j + 100 = j + 2 + d + (b + 1) by omega]
  rw [hbase] at hm
  have hsmall : m * 12 < 2 ^ (b + 1) := by
    have h₁ : m ≤ 3 ^ 16 := Nat.pow_le_pow_right (by decide)
      ((oddCount_le _ _).trans (by omega))
    exact (Nat.mul_le_mul_right 12 h₁).trans_lt
      (lt_of_lt_of_le (by decide : 3 ^ 16 * 12 < 2 ^ 84)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  change m ≤ _
  by_contra! h
  have h₁ := Nat.mul_le_mul_right (2 ^ (b + 1)) h
  have h₂ := Nat.mul_le_mul_left m hnear
  rw [Nat.succ_mul] at h₁
  rw [Nat.mul_add] at h₂
  omega

#print axioms peak_test
end Winding.Lower
