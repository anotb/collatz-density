import EightTables
import LeadColumn

/-! The fourth grid stops at origin + 16. The mixed suffix starts at origin + count. -/
namespace Winding.SlopeProducts.Mix.Lead
open Shift
open Slope.Bounded.Eight (row8 denom8 stop seam)

abbrev origin : ℕ := 2200000005500000
abbrev count : ℕ := 323918557278749
abbrev phase0 : ℕ := 223112345107879914621279322243

theorem endpoints :
    origin + 16 = 2200000005500016 ∧
    0 < origin ∧ origin + 120 ≤ seam ∧
    origin + count = Slope.Bounded.Eight.first ∧
    stop - origin = 2100088624276711 := by decide

def table (j : ℕ) : ℕ := if j<W then leadCol.get j else Mix.table .part0 j

def low (i : ℕ) := (A8*i+phase0)%R8

private theorem lead_low (i : ℕ) (hi : i<W) : Entry R8 (low i) (table i) := by
  have h : Entry R8 ((phase0 + (A8%R8)*i)%R8) (leadCol.get i) := lead_entries i hi
  have hh : ((A8%R8)*i)%R8 = (A8*i)%R8 := by
    rw [Nat.mul_mod (A8%R8),Nat.mod_mod,← Nat.mul_mod]
  rw [Nat.add_comm,← Nat.mod_add_mod ((A8%R8)*i),hh,Nat.mod_add_mod] at h
  rw [table,ite_eq_left hi]
  exact h

private theorem lead_mid (i : ℕ) (hi : i<W) : Entry R8 (mid8 i) (table (W+i)) := by
  rw [table,ite_eq_right (by omega : ¬W+i<W)]
  exact mid_factor .part0 hi

private theorem lead_high (i : ℕ) (hi : i<2*W) : Entry R8 (high8 i) (table (2*W+i)) := by
  rw [table,ite_eq_right (by omega : ¬2*W+i<W)]
  exact high_factor .part0 hi

theorem digits (z : ℕ) :
    (low (z%W) + (mid8 (z/W%W) + high8 (z/(W*W))))%R8 = row8 (z + origin) := by
  have hb : phase0 = (B8 + A8*origin)%R8 := by decide
  have hrow : row8 (z+origin) = (A8*z+phase0)%R8 := by
    rw [signed,hb,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc,Nat.add_comm (A8*origin)]
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [hrow,low,mid8,high8]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  refine congrArg (fun j : ℕ => j % R8) ?_
  conv_rhs => rw [hz]
  ring

theorem row {z : ℕ} (hz : z < count) :
    upper table z < 2^128 ∧
    Mantissa denom8.toNat (row8 (z + origin)) (upper table z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    unfold count at hz
    unfold W
    omega
  have hr := row_pos (show z + origin < stop by
    unfold count at hz
    unfold origin stop
    omega)
  rw [← digits] at hr
  have hu := normalized (by decide : R8 ≤ 2^100)
    (show low (z%W) < R8 from Nat.mod_lt _ (by decide))
    (show mid8 (z/W%W) < R8 from Nat.mod_lt _ (by decide))
    (show high8 (z/(W*W)) < R8 from Nat.mod_lt _ (by decide))
    hr (lead_low _ hi) (lead_mid _ hj) (lead_high _ hk)
  rw [← digits, show denom8.toNat = R8 by decide]
  exact hu.2.2

#print axioms endpoints
#print axioms digits
#print axioms row
end Winding.SlopeProducts.Mix.Lead
