import OpenGrid

/-!
# The preview inequalities use only the finite comparison

HistoryThreshold only needs dominance up to the length of the
specific preview. This version accepts the bounded witness directly
and keeps the trace predicate and the rounding inequality unchanged.
-/
namespace Winding.History.OpenPath
open Shift

variable {L D z s y r f : ℕ} {p q : ℤ} {Y : ℝ} {a : Trace}

theorem transported (hs : SmallDescent 48) (hq : 0 < q)
    (W : LocalWitness p q D z Y) (hD : L ≤ D) (hB : L ≤ 120) (hy : y%3 ≠ 0)
    (hlen : s ≤ L) (ht : oddCount y s < oddCount z L)
    (he : shortcut^[s] y = shortcut^[L] z) :
    (coeff z L : ℝ) * (2 * Y) ≤
      2^(L-s) * ((coeff y s : ℝ) * ((y : ℝ)-3/2)) := by
  have hsize : size y s < size z L := by unfold size; omega
  have h := W.dominant L hB y s hy (hlen.trans hD) hlen hsize he
  have hhi := high_before hs hy he (high_forward W.high L)
  have hint : hgt q z + 1 + p * ((oddCount z L - oddCount y s : ℕ) : ℤ) ≤
      hgt q y + q * ((L - s : ℕ) : ℤ) := by
    rw [Int.natCast_sub ht.le, Int.natCast_sub hlen]
    unfold score at h
    linarith only [Int.add_one_le_iff.mpr h]
  have hh := grid_mono hq hint
  rw [grid_mul, grid_pow, W.boundary, grid_mul q (hgt q y), grid_pow, grid_q hq,
    mul_comm (2 * Y), mul_comm (grid q (hgt q y))] at hh
  have hY : 0 ≤ 2 * Y := by rw [← W.boundary]; exact (grid_pos _ _).le
  have hlow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) W.rate.le (oddCount z L - oddCount y s)) hY
  have hb : (3 : ℝ)^(oddCount z L - oddCount y s) * (2 * Y) ≤
      2^(L-s) * ((y : ℝ)-3/2) :=
    (hlow.trans hh).trans (mul_le_mul_of_nonneg_left
      (height_spec (c := 3/2) le_rfl hq (hhi 0)).1 (by positivity))
  have hsplit : (coeff z L : ℝ) =
      (coeff y s : ℝ) * (3 : ℝ)^(oddCount z L - oddCount y s) := by
    unfold coeff
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le ht.le]
  rw [hsplit, mul_assoc, mul_left_comm ((2 : ℝ)^(L-s))]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem real_price (hs : SmallDescent 48) (hq : 0 < q) (W : LocalWitness p q D z Y)
    (hD : L ≤ D) (hL : L ≤ 24) (hz : z%2^L = r) (hm : Match L r a) :
    (weight L a : ℝ) ≤ 2 * ((coeff r L : ℝ) * ((z : ℝ) - 2 * Y) + offset r L) := by
  obtain ⟨y,hy,he,hp,hc,ht⟩ := lift_history hL hz hm (W.high L)
  have hprice := transported hs hq W hD (by omega) hy hm.1 ht he
  obtain ⟨hzp,hzc,_⟩ := low_word hz
  rw [hzp,hp] at hprice
  have hnat : coeff r L * z + offset r L =
      2^(L-a.len) * (coeff a.bits a.len * y + offset a.bits a.len) := by
    rw [← hzp, ← hzc, ← hp, ← hc]
    unfold coeff
    rw [← affine, ← affine, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm.1]
  have ha : (coeff r L : ℝ) * z + offset r L =
      2^(L-a.len) * ((coeff a.bits a.len : ℝ) * y + offset a.bits a.len) := by
    exact_mod_cast hnat
  unfold weight
  push_cast
  linarith only [ha,hprice]

/-- Every valid certificate gives a necessary lower bound on the
rounded starting credit. This is the complete arithmetic filter. -/
theorem integer_price (hs : SmallDescent 48) (hq : 0 < q) (W : LocalWitness p q D z Y)
    (hD : L ≤ D) (hL : L ≤ 24) (hz : z%2^L = r) (hm : Match L r a)
    (hi : 2048 * ((z : ℝ) - 2 * Y) ≤ initial f) :
    2048 * weight L a ≤ 2 * (coeff r L * initial f + 2048 * offset r L) := by
  have h : 2048 * (weight L a : ℝ) ≤
      2 * ((coeff r L : ℝ) * initial f + 2048 * offset r L) := by
    linarith only [real_price hs hq W hD hL hz hm,
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (coeff r L))]
  exact_mod_cast h

#print axioms transported
#print axioms real_price
#print axioms integer_price
end Winding.History.OpenPath
