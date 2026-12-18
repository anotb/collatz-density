import ShiftCandidate
import Peak

/-!
# Three conditional bounds for the shifted upper grid

J is the number of virtual prefixes tested. Any finite J suffices when the
corresponding grid check is verified. The first possible rational endpoint
is included in each conclusion.
-/

namespace Winding.Shift
open Real

variable {k J : ℕ} {x a : ℕ → ℕ}

private theorem row {p q u v : ℤ} {B M : ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hnt : ∃ i < k, 1 < x i)
    (hsmall : SmallDescent 48) (hgrid : GridCheck B q J)
    (hu : 0 ≤ u) (hv : 0 < v) (hp : 0 ≤ p) (hvq : v ≤ q) (hq : 2048 ≤ q)
    (hdet : p * v - q * u = 1) (hlow : (u : ℝ) * log 2 ≤ v * log 3)
    (hcap : Cap p q B)
    (hprice : (2 : ℝ) ^ M * ((p : ℝ) * log 2 / q - log 3) ≤ 138 / 100) :
    q ≤ (k : ℤ) ∧ p ≤ (clock k a : ℤ) ∧
    ((k : ℤ) = q ∧ (clock k a : ℤ) = p ∨ q + v ≤ (k : ℤ)) ∧
    ∃ t < k + clock k a, 2 ^ M < ordinary^[t] (x 0) := by
  have hq' : 0 < q := hv.trans_le hvq
  have hhi := shifted_rate C ho hnt hq' hcap hsmall hgrid
  obtain ⟨hk, hn, halt⟩ := farey hu hv hp hvq hdet (lower_rate C hv hlow) hhi
  refine ⟨hk, hn, halt, Peak.ordinary_peak C ho ?_⟩
  apply Peak.peak_departure C (departure_floor C ho hnt hsmall) (by omega) hq' hhi
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprice

/-- Conditional period and peak for the 91-bit shifted grid. -/
theorem period91 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridCheck 91 64021008208555 J) :
    64021008208555 ≤ k ∧ 101470897268921 ≤ clock k a ∧
    165491905477476 ≤ k + clock k a ∧
    (k = 64021008208555 ∧ clock k a = 101470897268921 ∨ 116470297728271 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 92 < ordinary^[t] (x 0) := by
  obtain ⟨hl₂, hu₂, hl₃, hu₃⟩ := log_intervals
  have hlow : (83130157078217 : ℝ) * log 2 ≤ 52449289519716 * log 3 := by
    linarith only [hu₂, hl₃]
  have hcap : Cap 101470897268921 64021008208555 91 := by
    norm_num [Cap, excess]
    linarith only [hl₂, hu₃]
  have hprice : (2 : ℝ) ^ 92 *
      (101470897268921 * log 2 / 64021008208555 - log 3) ≤ 138 / 100 := by
    linarith only [hu₂, hl₃]
  obtain ⟨hk, hn, halt, hpeak⟩ := row (p := 101470897268921) (u := 83130157078217)
    (v := 52449289519716) (M := 92) C ho hnt hsmall hgrid (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlow hcap hprice
  exact ⟨by omega, by omega, by omega, by omega, hpeak⟩

/-- Conditional period and peak for the 97-bit shifted grid. -/
theorem period97 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridCheck 97 431166034846567 J) :
    431166034846567 ≤ k ∧ 683381996816440 ≤ clock k a ∧
    1114548031663007 ≤ k + clock k a ∧
    (k = 431166034846567 ∧ clock k a = 683381996816440 ∨ 483615324366283 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 98 < ordinary^[t] (x 0) := by
  obtain ⟨hl₂, hu₂, hl₃, hu₃⟩ := log_intervals
  have hlow : (83130157078217 : ℝ) * log 2 ≤ 52449289519716 * log 3 := by
    linarith only [hu₂, hl₃]
  have hcap : Cap 683381996816440 431166034846567 97 := by
    norm_num [Cap, excess]
    linarith only [hl₂, hu₃]
  have hprice : (2 : ℝ) ^ 98 *
      (683381996816440 * log 2 / 431166034846567 - log 3) ≤ 138 / 100 := by
    linarith only [hu₂, hl₃]
  obtain ⟨hk, hn, halt, hpeak⟩ := row (p := 683381996816440) (u := 83130157078217)
    (v := 52449289519716) (M := 98) C ho hnt hsmall hgrid (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlow hcap hprice
  exact ⟨by omega, by omega, by omega, by omega, hpeak⟩

/-- Conditional period and peak for the 98-bit shifted grid. -/
theorem period98 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridCheck 98 914781359212850 J) :
    914781359212850 ≤ k ∧ 1449894150711097 ≤ clock k a ∧
    2364675509923947 ≤ k + clock k a ∧
    (k = 914781359212850 ∧ clock k a = 1449894150711097 ∨ 1398396683579133 ≤ k) ∧
    ∃ t < k + clock k a, 2 ^ 99 < ordinary^[t] (x 0) := by
  obtain ⟨hl₂, hu₂, hl₃, hu₃⟩ := log_intervals
  have hlow : (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 := by
    linarith only [hu₂, hl₃]
  have hcap : Cap 1449894150711097 914781359212850 98 := by
    norm_num [Cap, excess]
    linarith only [hl₂, hu₃]
  have hprice : (2 : ℝ) ^ 99 *
      (1449894150711097 * log 2 / 914781359212850 - log 3) ≤ 138 / 100 := by
    linarith only [hu₂, hl₃]
  obtain ⟨hk, hn, halt, hpeak⟩ := row (p := 1449894150711097) (u := 766512153894657)
    (v := 483615324366283) (M := 99) C ho hnt hsmall hgrid (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hlow hcap hprice
  exact ⟨by omega, by omega, by omega, by omega, hpeak⟩

#print axioms period91
#print axioms period97
#print axioms period98
end Winding.Shift
