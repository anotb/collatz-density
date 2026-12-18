import ShiftMask
import ShiftPeriod
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# From a finite integer scan to period and peak bounds

Each residue uses one integer mantissa, shared across octaves. The exact
enclosure is a statement about integers. The proof does not enumerate
the mantissas or claim that the external return checks have been run.
-/

namespace Winding.Shift
open Real

/-- A 127-bit scaled mantissa overestimates its exact target by at most 64 units. -/
def Mantissa (q r u : ℕ) : Prop :=
  (u - 64) ^ q ≤ 2 ^ (127 * q + r) ∧ 2 ^ (127 * q + r) ≤ u ^ q

def sample (u b : ℕ) : ℕ := u / 2 ^ (120 - b)

/-- The only computation required above the base interval. A return of the
original candidate is required also when the credit guard retains it. -/
def IntegerCheck (B q L N : ℕ) : Prop :=
  ∀ r : ℕ, r < q → ∃ u : ℕ, Mantissa q r u ∧
    ∀ b : ℕ, 47 ≤ b → b < B → Pass (sample u b) L N →
      ∃ t : ℕ, shortcut^[t] (decode (sample u b)) < 2 ^ 48

variable {b B q r u L N k : ℕ} {x a : ℕ → ℕ}

theorem mantissa_bounds (hq : 0 < q) (h : Mantissa q r u) :
    (2 : ℝ) ^ 127 * grid q r ≤ u ∧ (u : ℝ) ≤ 2 ^ 127 * grid q r + 64 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : ((2 : ℝ) ^ 127 * grid q r) ^ q = 2 ^ (127 * q + r) := by
    unfold grid
    rw [mul_pow, ← pow_mul, Int.cast_natCast, Int.cast_natCast,
      ← rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ hqr.ne', rpow_natCast, pow_add]
  have h₁ : ((u - 64 : ℕ) : ℝ) ^ q ≤ ((2 : ℝ) ^ 127 * grid q r) ^ q := by
    rw [he]
    exact_mod_cast h.1
  have h₂ : ((2 : ℝ) ^ 127 * grid q r) ^ q ≤ (u : ℝ) ^ q := by
    rw [he]
    exact_mod_cast h.2
  have hg := grid_pos (q : ℤ) (r : ℤ)
  have hd := le_of_pow_le_pow_left₀ hq.ne' (by positivity) h₁
  have hu : (u : ℝ) ≤ ((u - 64 : ℕ) : ℝ) + 64 := by
    exact_mod_cast (show u ≤ u - 64 + 64 by omega)
  exact ⟨le_of_pow_le_pow_left₀ hq.ne' (by positivity) h₂, le_trans hu (add_le_add hd le_rfl)⟩

noncomputable def point (u b : ℕ) : ℝ := (u : ℝ) / 2 ^ (127 - b)

theorem point_encloses (hq : 0 < q) (h : Mantissa q r u) (hb : b ≤ 106) :
    Encloses (2 ^ b * grid q r) (point u b) := by
  obtain ⟨hlo, hhi⟩ := mantissa_bounds hq h
  have hd : 0 < (2 : ℝ) ^ (127 - b) := by positivity
  have he : (2 : ℝ) ^ b * grid q r * 2 ^ (127 - b) = 2 ^ 127 * grid q r := by
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
  have herr : (2 : ℝ) ^ 21 ≤ 2 ^ (127 - b) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold Encloses point
  constructor
  · rw [le_div_iff₀ hd, he]
    exact hlo
  · rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, he]
    linarith only [hhi, herr]

theorem sample_eq (u : ℕ) (hb : b ≤ 106) : sample u b = scaled (point u b) := by
  have he : 128 * point u b = (u : ℝ) / ((2 ^ (120 - b) : ℕ) : ℝ) := by
    unfold point
    rw [show 127 - b = 7 + (120 - b) by omega, pow_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  rw [scaled, he, Nat.floor_div_eq_div]
  rfl

theorem of_integer_check (hq : 0 < q) (hB : B ≤ 107) (hL : 8 ≤ L) (hN : N ≤ 10)
    (hcheck : IntegerCheck B q L N) : GridCheck B q (max L (12 * N)) := by
  intro b hf hb r hr hrq z he
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  obtain ⟨u, hm, hs⟩ := hcheck r (by exact_mod_cast hrq)
  obtain ⟨hz, hp⟩ := pass_of_eligible he (point_encloses hq hm (by omega)) hL
    (le_max_left _ _) hN (le_max_right _ _)
  rw [← sample_eq u (by omega)] at hz hp
  rw [← hz]
  exact hs b hf hb hp

/-- One of the supported front lengths and block counts, uniform across the scan. -/
def Scanned (B q : ℕ) : Prop :=
  ∃ L N : ℕ, 12 ≤ L ∧ L ≤ 24 ∧ 2 ≤ N ∧ N ≤ 10 ∧ IntegerCheck B q L N

private theorem grid_of_scan (hq : 0 < q) (hB : B ≤ 98) (hs : Scanned B q) :
    ∃ J, GridCheck B q J := by
  obtain ⟨L, N, hL, _, _, hN, hcheck⟩ := hs
  exact ⟨_, of_integer_check hq (by omega) (by omega) hN hcheck⟩

theorem scan91 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hs : Scanned 91 64021008208555) :
    64021008208555 ≤ k ∧ 101470897268921 ≤ clock k a ∧
    165491905477476 ≤ k + clock k a ∧
    (k = 64021008208555 ∧ clock k a = 101470897268921 ∨ 116470297728271 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 92 < ordinary^[t] (x 0) := by
  obtain ⟨_, hg⟩ := grid_of_scan (by decide) (by decide) hs
  exact period91 C ho hnt hsmall hg

theorem scan97 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hs : Scanned 97 431166034846567) :
    431166034846567 ≤ k ∧ 683381996816440 ≤ clock k a ∧
    1114548031663007 ≤ k + clock k a ∧
    (k = 431166034846567 ∧ clock k a = 683381996816440 ∨ 483615324366283 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 98 < ordinary^[t] (x 0) := by
  obtain ⟨_, hg⟩ := grid_of_scan (by decide) (by decide) hs
  exact period97 C ho hnt hsmall hg

theorem scan98 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hs : Scanned 98 914781359212850) :
    914781359212850 ≤ k ∧ 1449894150711097 ≤ clock k a ∧
    2364675509923947 ≤ k + clock k a ∧
    (k = 914781359212850 ∧ clock k a = 1449894150711097 ∨ 1398396683579133 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 99 < ordinary^[t] (x 0) := by
  obtain ⟨_, hg⟩ := grid_of_scan (by decide) (by decide) hs
  exact period98 C ho hnt hsmall hg

#print axioms mantissa_bounds
#print axioms point_encloses
#print axioms sample_eq
#print axioms of_integer_check
#print axioms scan91
#print axioms scan97
#print axioms scan98
end Winding.Shift
