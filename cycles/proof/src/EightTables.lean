import EightColumns
import EightCap

/-! Four mixed grids and the fifth prefix on the previous slope. -/
namespace Winding.SlopeProducts.Mix
open Shift
open Slope.Bounded.Eight (row8 denom8 stop)

inductive Block where
  | part0 | part1 | part2 | part3
  deriving DecidableEq

abbrev B8 : ℕ := 143822560760717044728293624976

def origin : Block → ℕ
  | .part0 => 2523918562778749
  | .part1 => 3073674376666749
  | .part2 => 3623430190554749
  | .part3 => 4173186004442749

def count : Block → ℕ
  | .part3 => 126902625333962
  | _ => 549755813888000

def phase0 : Block → ℕ
  | .part0 => 16961053714095161957227665370
  | .part1 => 17741337698524153040136130699
  | .part2 => 18521621682953144123044596028
  | .part3 => 19301905667382135205953061357

def lowWord : Block → ℕ → ℕ
  | .part0 => low0Col.get
  | .part1 => low1Col.get
  | .part2 => low2Col.get
  | .part3 => low3Col.get

def table (b : Block) (j : ℕ) : ℕ :=
  if j < W then lowWord b j
  else if j < 2*W then midCol.get (j-W)
  else highCol.get (j-2*W)

def low8 (b : Block) (i : ℕ) := (A8*i+phase0 b)%R8
def mid8 (i : ℕ) := (A8*W*i)%R8
def high8 (i : ℕ) := (A8*(W*W)*i)%R8

theorem layouts :
    origin .part0 = Slope.Bounded.Eight.first ∧
    origin .part0 + count .part0 = origin .part1 ∧
    origin .part1 + count .part1 = origin .part2 ∧
    origin .part2 + count .part2 = origin .part3 ∧
    origin .part3 + count .part3 = stop := by decide

theorem within (b : Block) : origin b + count b ≤ stop ∧ count b < 2^49 := by
  cases b <;> decide

theorem locate {r : ℕ} (hl : Slope.Bounded.Eight.first ≤ r) (hu : r < stop) :
    ∃ b : Block, ∃ z < count b, z + origin b = r := by
  by_cases h : r < origin .part1
  · exact ⟨.part0,r-origin .part0,by have := layouts; omega,by have := layouts; omega⟩
  by_cases h' : r < origin .part2
  · exact ⟨.part1,r-origin .part1,by have := layouts; omega,by omega⟩
  by_cases h'' : r < origin .part3
  · exact ⟨.part2,r-origin .part2,by have := layouts; omega,by omega⟩
  exact ⟨.part3,r-origin .part3,by have := layouts; omega,by omega⟩

private theorem reduce_mul (x i : ℕ) :
    ((x%R8)*i)%R8 = (x*i)%R8 := by
  rw [Nat.mul_mod (x%R8),Nat.mod_mod,← Nat.mul_mod]

theorem low_factor (b : Block) {i : ℕ} (hi : i < W) :
    Entry R8 (low8 b i) (table b i) := by
  have h : Entry R8 ((phase0 b + A8%R8*i)%R8) (lowWord b i) := by
    cases b
    · exact low0_entries i hi
    · exact low1_entries i hi
    · exact low2_entries i hi
    · exact low3_entries i hi
  rw [Nat.add_comm,← Nat.mod_add_mod ((A8%R8)*i),reduce_mul,Nat.mod_add_mod] at h
  rw [table,ite_eq_left hi]
  exact h

theorem mid_factor (b : Block) {i : ℕ} (hi : i < W) :
    Entry R8 (mid8 i) (table b (W+i)) := by
  have h : Entry R8 ((0 + A8*W%R8*i)%R8) (midCol.get i) := mid_entries i hi
  rw [Nat.zero_add,reduce_mul] at h
  rw [table,ite_eq_right (by omega : ¬W+i<W),ite_eq_left (by omega : W+i<2*W),
      Nat.add_sub_cancel_left]
  exact h

theorem high_factor (b : Block) {i : ℕ} (hi : i < 2*W) :
    Entry R8 (high8 i) (table b (2*W+i)) := by
  have h : Entry R8 ((0 + A8*(W*W)%R8*i)%R8) (highCol.get i) := high_entries i hi
  rw [Nat.zero_add,reduce_mul] at h
  rw [table,ite_eq_right (by omega : ¬2*W+i<W),ite_eq_right (by omega : ¬2*W+i<2*W),
      Nat.add_sub_cancel_left]
  exact h

theorem signed (z : ℕ) : row8 z = (A8*z + B8)%R8 := by
  have hr : denom8 = (R8:ℤ) := by decide
  have he : (A8*z+B8 : ℕ) = (Slope.Bounded.Eight.intercept +
        Slope.Bounded.Eight.numer*((z:ℤ)-16)) + denom8*26 := by
    push_cast
    norm_num [Slope.Bounded.Eight.intercept,Slope.Bounded.Eight.numer,denom8,A8,B8]
    ring
  unfold row8
  rw [← Int.add_mul_emod_self_left (Slope.Bounded.Eight.intercept +
      Slope.Bounded.Eight.numer*((z:ℤ)-16)) denom8 26]
  rw [← he,hr,← Int.natCast_emod,Int.toNat_natCast]


theorem digits8 (b : Block) (z : ℕ) :
    (low8 b (z%W) + (mid8 (z/W%W) + high8 (z/(W*W))))%R8 = row8 (z + origin b) := by
  have hb : phase0 b = (B8 + A8*origin b)%R8 := by cases b <;> decide
  have hrow : row8 (z+origin b) = (A8*z+phase0 b)%R8 := by
    rw [signed,hb,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc,Nat.add_comm (A8*origin b)]
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [hrow,low8,mid8,high8]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  congr 1
  conv_rhs => rw [hz]
  ring

/-- A single modular inverse excludes a zero anywhere in the four ranges. -/
theorem row_pos {z : ℕ} (hz : z < stop) : 0 < row8 z := by
  rw [signed]
  by_contra! hh
  have h : (A8*z+B8)%R8 = 0 := Nat.eq_zero_of_le_zero hh
  let inv := 133017806436864651270789631964
  let b₀ := 54510001786764737379938783592
  have ht : inv * (A8*z+B8) =
      z+b₀+R8*(210828235130615703195140800595*z+85211205268630070061222715608) := by
    unfold inv A8 B8 R8 b₀
    ring
  have hd : (inv * (A8*z+B8))%R8 = 0 := by
    rw [Nat.mul_mod,h,Nat.mul_zero,Nat.zero_mod]
  have hlt : z+b₀ < R8 :=
    (Nat.add_lt_add_right hz _).trans_le (by unfold b₀; decide)
  rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt] at hd
  exact (show 0 < z+b₀ from (by unfold b₀; decide : 0 < b₀).trans_le (Nat.le_add_left _ _)).ne' hd

theorem row_mantissa8 (b : Block) {z : ℕ} (hz : z < count b) :
    upper (table b) z < 2^128 ∧
    Mantissa denom8.toNat (row8 (z + origin b)) (upper (table b) z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    have := (within b).2
    unfold W
    omega
  have hr := row_pos (show z + origin b < stop by have := (within b).1; omega)
  rw [← digits8] at hr
  have hu := normalized (by decide : R8 ≤ 2^100)
    (show low8 b (z%W) < R8 from Nat.mod_lt _ (by decide))
    (show mid8 (z/W%W) < R8 from Nat.mod_lt _ (by decide))
    (show high8 (z/(W*W)) < R8 from Nat.mod_lt _ (by decide))
    hr (low_factor b hi) (mid_factor b hj) (high_factor b hk)
  rw [← digits8, show denom8.toNat = R8 by decide]
  exact hu.2.2

#print axioms layouts
#print axioms within
#print axioms locate
#print axioms low_factor
#print axioms mid_factor
#print axioms high_factor
#print axioms signed
#print axioms digits8
#print axioms row_pos
#print axioms row_mantissa8
end Winding.SlopeProducts.Mix


namespace Winding.SlopeProducts.MixFifth
open Shift
abbrev shift : ℕ := 2200000000000000
abbrev B₄ : ℕ := 56866064834288050000005500016

theorem phase_shift : B₄ = (B₀ + A*shift)%R := by decide

def low (i : ℕ) := (A*i+B₄)%R

def table (j : ℕ) : ℕ := if j<W then fifthCol.get j else Cert.table j

private theorem fifth_low (i : ℕ) (hi : i<W) : Entry R (low i) (table i) := by
  have h : Entry R ((B₄ + (A%R)*i)%R) (fifthCol.get i) := fifth_entries i hi
  have hh : ((A%R)*i)%R = (A*i)%R := by
    rw [Nat.mul_mod (A%R),Nat.mod_mod,← Nat.mul_mod]
  rw [Nat.add_comm,← Nat.mod_add_mod ((A%R)*i),hh,Nat.mod_add_mod] at h
  rw [table,ite_eq_left hi]
  exact h

private theorem fifth_mid (i : ℕ) (hi : i<W) : Entry R (mid i) (table (W+i)) := by
  rw [table,ite_eq_right (by omega : ¬W+i<W)]
  exact Cert.factors.2.1 i hi

private theorem fifth_high (i : ℕ) (hi : i<2*W) : Entry R (high i) (table (2*W+i)) := by
  rw [table,ite_eq_right (by omega : ¬2*W+i<W)]
  exact Cert.factors.2.2 i hi

/-- The signed offset of sixteen is already included in B₀. -/
theorem physical_row (z : ℕ) : Slope.row (z + shift) = (A*z+B₄)%R := by
  rw [signed_row,phase_shift,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc,Nat.add_comm (A*shift)]

theorem digits (z : ℕ) :
    (low (z%W) + (mid (z/W%W) + high (z/(W*W))))%R = Slope.row (z + shift) := by
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [physical_row,low,mid,high]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  congr 1
  conv_rhs => rw [hz]
  ring

/-- Normalization needs a positive final residue throughout the fifth grid. -/
theorem nonzero {z : ℕ} (hz : z < Slope.count) : 0 < Slope.row (z + shift) := by
  rw [physical_row]
  by_contra! hn
  have h0 : (A*z+B₄)%R = 0 := by omega
  have hm : 550000000000000 ∣ R := ⟨431166034846567,by decide⟩
  have h₁ : (A*z+B₄)%550000000000000 = 0 := by rw [← Nat.mod_mod_of_dvd _ hm,h0,Nat.zero_mod]
  have h₂ : (A*z+B₄+z)%550000000000000 = 5500016 := by
    have he : A*z+B₄+z = B₄ + 550000000000000*(683381996816440*z) := by
      unfold A
      ring
    rw [he,Nat.add_mul_mod_self_left]
    decide
  have h₃ : z%550000000000000 = 5500016 := by
    rw [Nat.add_mod,h₁,zero_add,Nat.mod_mod] at h₂
    exact h₂
  have hcases : z = 5500016 ∨ z = 550000005500016 := by
    unfold Slope.count at hz
    omega
  rcases hcases with rfl | rfl <;> norm_num [A,B₄,R] at h0

theorem concrete_row {z : ℕ} (hz : z < Slope.count) :
    upper table z < 2^128 ∧
    Mantissa Slope.denom.toNat (Slope.row (z + shift)) (upper table z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    unfold Slope.count at hz
    unfold W
    omega
  have hr := nonzero hz
  rw [← digits] at hr
  have hu := normalized (by decide : R ≤ 2^100)
    (show low (z%W) < R from Nat.mod_lt _ (by decide))
    (show mid (z/W%W) < R from Nat.mod_lt _ (by decide))
    (show high (z/(W*W)) < R from Nat.mod_lt _ (by decide))
    hr (fifth_low _ hi) (fifth_mid _ hj) (fifth_high _ hk)
  rw [← denom_eq,← digits]
  exact hu.2.2


#print axioms phase_shift
#print axioms physical_row
#print axioms digits
#print axioms nonzero
#print axioms concrete_row
end Winding.SlopeProducts.MixFifth
