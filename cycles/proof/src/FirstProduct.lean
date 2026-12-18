import FirstColumns

/-!
# The literal four-column table at denominator Q

The first three columns have 65,536 live entries each. The fourth has
two live entries. Its remaining zero padding is never addressed.
-/
namespace Winding.SlopeProducts.Cert.InitialGrid
open Shift History History.OpenPath

def fixedTable (j : ℕ) : ℕ :=
  if j < W then col0.get j
  else if j < 2*W then col1.get (j-W)
  else if j < 3*W then col2.get (j-2*W)
  else if j < 3*W+2 then col3.get (j-3*W)
  else 0

variable {j r a : ℕ} {v : Box}

theorem padding (hj : 3*W+2 ≤ j) : fixedTable j = 0 := by
  rw [fixedTable,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem cancel (j : ℕ) : grid R (ratio*j : ℕ) = grid Q j := by
  have he : R = ratio*Q := by decide
  unfold grid
  rw [he]
  simp only [Int.cast_natCast,Nat.cast_mul,Int.cast_mul]
  have h : 0 < (ratio:ℝ) := by unfold ratio; positivity
  rw [mul_div_mul_left _ _ h.ne']

private theorem transfer {k : ℕ} (hv : v.r = ratio*k) (hr : k*j < Q)
    (h : Entry R (phase first v j) a) : Entry Q (k*j) a := by
  have hs : ratio*(k*j) < R := Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < ratio)
  have hp : phase first v j = ratio*(k*j) := by
    change (0 + v.r*j)%R = _
    rw [Nat.zero_add,hv,Nat.mul_assoc,Nat.mod_eq_of_lt hs]
  unfold Entry at h ⊢
  rwa [hp,cancel] at h

theorem entry0 (hj : j < W) : Entry Q j (fixedTable j) := by
  rw [fixedTable,ite_eq_left hj]
  have h := transfer (v := stride0) (k := 1) (by decide)
    (j := j) (by unfold W at hj; unfold Q; omega) (entries0 _ hj)
  rwa [Nat.one_mul] at h

theorem entry1 (hj : j < W) : Entry Q (W*j) (fixedTable (W+j)) := by
  rw [fixedTable,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact transfer (v := stride1) rfl (by unfold W Q at *; omega) (entries1 j hj)

theorem entry2 (hj : j < W) : Entry Q (W*W*j) (fixedTable (2*W+j)) := by
  rw [fixedTable,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  exact transfer (v := stride2) rfl (by unfold W Q at *; omega) (entries2 j hj)

theorem entry3 (hj : j < 2) : Entry Q (W*W*W*j) (fixedTable (3*W+j)) := by
  rw [fixedTable,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact transfer (v := stride3) rfl (by unfold W Q; omega) (entries3 j hj)

private theorem factor (h : Entry Q r a) : Factor Q r a := by
  have hp : 0 < (D:ℝ)*grid Q r := mul_pos (by unfold D; positivity) (grid_pos _ _)
  change (a:ℝ) ≤ (D:ℝ)*grid Q r ∧ (D:ℝ)*grid Q r ≤ (a:ℝ)+2
  rw [show a = ⌊(D:ℝ)*grid Q r⌋₊ from h]
  exact ⟨Nat.floor_le hp.le,by linarith only [Nat.lt_floor_add_one ((D:ℝ)*grid Q r)]⟩

def upper97 (r : ℕ) : ℕ :=
  product (product (product (fixedTable (r%W))
    (fixedTable (W + r/W%W))) (fixedTable (2*W + r/(W*W)%W)))
    (fixedTable (3*W + r/(W*W*W))) + 64

theorem digits97 (r : ℕ) :
    r%W + W*(r/W%W) + W*W*(r/(W*W)%W) + W*W*W*(r/(W*W*W)) = r := by
  unfold W
  omega

/-- The scanner rounds once after the left-associated four-factor product. -/
theorem row97 (hr : r < Q) :
    upper97 r < 2^128 ∧ Mantissa Q r (upper97 r) := by
  have ha := factor (entry0 (Nat.mod_lt r (by decide : 0 < W)))
  have hb := factor (entry1 (Nat.mod_lt (r/W) (by decide : 0 < W)))
  have hc := factor (entry2 (Nat.mod_lt (r/(W*W)) (by decide : 0 < W)))
  have hj : r/(W*W*W) < 2 := by unfold W; unfold Q at hr; omega
  have hd := factor (entry3 hj)
  have hh := four_factors (by decide : Q ≤ 2^56) (by rw [digits97]; exact hr) ha hb hc hd
  rw [digits97] at hh
  exact ⟨hh.2.2,hh.2.1⟩

#print axioms padding
#print axioms entry0
#print axioms entry1
#print axioms entry2
#print axioms entry3
#print axioms digits97
#print axioms row97
end Winding.SlopeProducts.Cert.InitialGrid
