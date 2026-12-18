import SlopeNormalize
import MovingPeriod

/-!
# The signed row index and the three physical columns

The single array has lengths 65536, 65536 and 131072. The translation
by sixteen is included in the first column. Only the floor identities
of the array entries and the integer return checks are external.
-/
namespace Winding.SlopeProducts
open Shift History History.OpenPath Real
noncomputable section

abbrev W : ℕ := 65536
abbrev R : ℕ := 237141319165611850000000000000
abbrev A : ℕ := 375860098249041999999999999999
abbrev B₀ : ℕ := 151912726321236650000005500016

theorem denom_eq : R = Slope.denom.toNat := by decide

def low (i : ℕ) : ℕ := (A*i+B₀)%R
def mid (i : ℕ) : ℕ := (A*W*i)%R
def high (i : ℕ) : ℕ := (A*(W*W)*i)%R

def Factors (T : ℕ → ℕ) : Prop :=
  (∀ i < W, Entry R (low i) (T i)) ∧
  (∀ i < W, Entry R (mid i) (T (W+i))) ∧
  (∀ i < 2*W, Entry R (high i) (T (2*W+i)))

def upper (T : ℕ → ℕ) (z : ℕ) : ℕ :=
  combined (T (z%W)) (T (W + z/W%W)) (T (2*W + z/(W*W))) + 64

theorem signed_row (z : ℕ) : Slope.row z = (A*z + B₀)%R := by
  have hr : Slope.denom = (R:ℤ) := by decide
  have he : (A*z+B₀ : ℕ) = (Slope.budget + Slope.slope*((z:ℤ)-16)) + Slope.denom*26 := by
    push_cast
    norm_num [Slope.budget,Slope.slope,Slope.denom,Slope.M,Q,P,A,B₀]
    ring
  unfold Slope.row
  rw [← Int.add_mul_emod_self_left (Slope.budget + Slope.slope*((z:ℤ)-16)) Slope.denom 26]
  rw [← he,hr,← Int.natCast_emod,Int.toNat_natCast]

theorem digits (z : ℕ) :
    (low (z%W) + (mid (z/W%W) + high (z/(W*W))))%R = Slope.row z := by
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [signed_row,low,mid,high]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  congr 1
  conv_rhs => rw [hz]
  ring

theorem nonzero {z : ℕ} (hz : z < Slope.count) : 0 < Slope.row z := by
  rw [signed_row]
  by_contra! hn
  have h0 : (A*z+B₀)%R = 0 := by omega
  let m : ℕ := 550000000000000
  have hm : m ∣ R := ⟨431166034846567,by decide⟩
  have h₁ : (A*z+B₀)%m = 0 := by rw [← Nat.mod_mod_of_dvd _ hm,h0,Nat.zero_mod]
  have h₂ : (A*z+B₀+z)%m = 5500016 := by
    have he : A*z+B₀+z = B₀ + m*(683381996816440*z) := by
      unfold m A
      ring
    rw [he,Nat.add_mul_mod_self_left]
    decide
  have h₃ : z%m = 5500016 := by
    rw [Nat.add_mod,h₁,zero_add,Nat.mod_mod] at h₂
    exact h₂
  have hcases : z = 5500016 ∨ z = 550000005500016 := by
    unfold m at h₃
    unfold Slope.count at hz
    omega
  rcases hcases with rfl | rfl <;> norm_num [A,B₀,R] at h0

variable {T : ℕ → ℕ} {F : Table}

/-- This is the exact Mantissa predicate consumed by MovingSweep. -/
theorem row_mantissa (ht : Factors T) {z : ℕ} (hz : z < Slope.count) :
    upper T z < 2^128 ∧ Mantissa Slope.denom.toNat (Slope.row z) (upper T z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    unfold Slope.count at hz
    unfold W
    omega
  have h₁ := ht.1 _ hi
  have h₂ := ht.2.1 _ hj
  have h₃ := ht.2.2 _ hk
  have hr := nonzero hz
  rw [← digits] at hr
  have hu := normalized (by decide : R ≤ 2^100)
    (show low (z%W) < R from Nat.mod_lt _ (by decide))
    (show mid (z/W%W) < R from Nat.mod_lt _ (by decide))
    (show high (z/(W*W)) < R from Nat.mod_lt _ (by decide)) hr h₁ h₂ h₃
  rw [← denom_eq,← digits]
  exact hu.2.2

def Returned (T F : ℕ → ℕ) : Prop :=
  ∀ z < Slope.count, ∀ b, 47 ≤ b → b < 101 →
    OldCell (sample (upper T z) b) ∨ NewCell F (sample (upper T z) b)

theorem to_scan (ht : Factors T) (hr : Returned T F) : Slope.Scanned F := by
  intro z hz
  have hu := row_mantissa ht hz
  exact ⟨upper T z,hu.1,hu.2,hr z hz⟩

theorem period {z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hc : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (hr : Returned T Eval.head.get) :
    2364675509923947 ≤ n ∧
    914781359212850 ≤ Ordinary.oddVisits z n ∧
    1449894150711097 ≤ n - Ordinary.oddVisits z n ∧
    (Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947 ∨
       1345947394059417 ≤ Ordinary.oddVisits z n) :=
  Slope.longer_return hz hn hc hne hs Eval.head_valid hm (to_scan ht hr)

#print axioms signed_row
#print axioms digits
#print axioms nonzero
#print axioms row_mantissa
#print axioms to_scan
#print axioms period
end
end Winding.SlopeProducts
