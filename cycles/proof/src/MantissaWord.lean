import MantissaGrid

/-!
# A prescribed interval on the circle of binary logarithms

The two consecutive grid cells straddle the left endpoint of the
interval. Their chosen occupants cannot both be far from it.
-/

noncomputable section
namespace Winding.Mantissa
open Real

variable {x a : ℕ → ℕ}

private theorem place {j : ℤ} (i : ℕ) (m : ℤ)
    (he : index x a i + P * i = j + Q * m) :
    coordinate (x i) - (Q : ℝ) * ((m - halved a i : ℤ) : ℝ) =
      j + (raw x a i - index x a i) := by
  have hx := congrArg (Int.cast : ℤ → ℝ) he
  unfold raw
  push_cast at hx ⊢
  linarith only [hx]

private theorem part (x a : ℕ → ℕ) (i : ℕ) :
    0 ≤ raw x a i - index x a i ∧ raw x a i - index x a i < 1 := by
  have h1 : (index x a i : ℝ) ≤ raw x a i := Int.floor_le _
  have h2 : raw x a i < (index x a i : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith only [h1, h2]

/-- A free choice of the real location, including places across a dyadic boundary. -/
theorem arc (h : Path x a) (hg : GridDescent 48 88 Q) (w : ℝ) :
    ∃ (i : ℕ) (m : ℤ), i < span ∧
      w + Q * (m : ℝ) ≤ coordinate (x i) ∧
      coordinate (x i) < w + Q * (m : ℝ) + 1101/1000 := by
  let j := ⌊w⌋ + 1
  have hc := loss h span 1 (by push_cast; exact prices.1)
  obtain ⟨i, m, hi, hm, hf⟩ := pair _ (nonincrease h hg) hc j
  have hp := place (x := x) (a := a) i m hm
  have hp' := place (x := x) (a := a) (j := j - 1) (i+skip) (m+8573543875303)
    (by rw [hf, Nat.cast_add, mul_add]; unfold Q P skip at *; omega)
  have hdiff : raw x a i - index x a i <
      raw x a (i+skip) - index x a (i+skip) + 101/1000 := by
    rw [hf]
    have ha := keep h i skip
    have hd := prices.2.2
    simp only [skip, Nat.cast_ofNat] at ha hd ⊢
    linarith only [ha, hd]
  have hw : w < (j : ℝ) ∧ (j : ℝ) ≤ w + 1 := by
    dsimp only [j]
    push_cast
    exact ⟨Int.lt_floor_add_one _, add_le_add_left (Int.floor_le w) 1⟩
  rw [show ((j - 1 : ℤ) : ℝ) = (j : ℝ) - 1 by norm_cast] at hp'
  by_cases hy : w ≤ (j : ℝ) - 1 + (raw x a (i+skip) - index x a (i+skip))
  · refine ⟨i+skip, m + 8573543875303 - halved a (i+skip), hi, ?_, ?_⟩
    · linarith only [hy, hp']
    · have hu := (part x a (i+skip)).2
      have hh := hw.2
      push_cast at hp' hh hu ⊢
      linarith only [hp', hh, hu]
  refine ⟨i, m - halved a i, by omega, ?_, ?_⟩
  · linarith only [hw.1, hp, (part x a i).1]
  · have hl := not_le.mp hy
    push_cast at hl hp hdiff ⊢
    linarith only [hl, hp, hdiff]

theorem room {b : ℕ} (hb : 0 < b) (hb' : b < 2^43) :
    coordinate b + 1101/1000 ≤ coordinate (b+1) := by
  let z := (b : ℝ)
  have hz : 0 < z := by unfold z; exact_mod_cast hb
  have hz' : z + 1 ≤ 8796093022208 := by
    unfold z
    exact_mod_cast (show b + 1 ≤ 8796093022208 by omega)
  have hl : 1 / (z+1) ≤ log (z+1) - log z := by
    have hh := log_le_sub_one_of_pos (div_pos hz (show 0 < z+1 by positivity))
    rw [log_div hz.ne' (by positivity)] at hh
    have he : 1/(z+1) + z/(z+1) = 1 := by field_simp; ring
    linarith only [he, hh]
  have hl' := one_div_le_one_div_of_le (by positivity : 0 < z+1) hz'
  have hu := log_intervals.2.1
  unfold coordinate Q
  rw [Nat.cast_add, Nat.cast_one]
  push_cast
  change (11571718688839 : ℝ) * log z / log 2 + 1101/1000 ≤ 11571718688839 * log (z+1) / log 2
  have := ln2
  field_simp
  linarith only [hl, hl', hu]

/-- Every positive binary word of length at most 43 occurs as a leading word
of an odd input, under the stated finite grid and path hypotheses. -/
theorem leading (h : Path x a) (hg : GridDescent 48 88 Q)
    (b : ℕ) (hb : 0 < b) (hb' : b < 2^43) :
    ∃ i m : ℕ, i < span ∧ b * 2^m ≤ x i ∧ x i < (b+1) * 2^m := by
  obtain ⟨i, m, hi, hlo, hhi⟩ := arc h hg (coordinate b)
  have hb1 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hb2 : 0 < ((b+1 : ℕ) : ℝ) := by positivity
  have hx := h.pos i
  have hr := room hb hb'
  have hu : coordinate (x i) < coordinate (b+1) + Q * (m : ℝ) := by
    rw [add_right_comm] at hhi
    exact hhi.trans_le (add_le_add_left hr _)
  have h2 := ln2
  have hlog₀ : log (b : ℝ) + (m : ℝ)*log 2 ≤ log (x i : ℝ) := by
    unfold coordinate Q at hlo
    push_cast at hlo
    field_simp at hlo
    linarith only [hlo]
  have hlog₁ : log (x i : ℝ) < log ((b+1 : ℕ) : ℝ) + (m : ℝ)*log 2 := by
    unfold coordinate Q at hu
    rw [show ((11571718688839 : ℤ) : ℝ) = 11571718688839 by norm_num] at hu
    field_simp at hu
    linarith only [hu]
  have hm : 0 ≤ m := by
    by_contra! hm
    have hm' : (m : ℝ) < 0 := by exact_mod_cast hm
    have hv : ((b+1 : ℕ) : ℝ) ≤ x i := by
      exact_mod_cast (show b+1 ≤ x i by have := h.floor48 i; omega)
    linarith only [hlog₁, log_le_log hb2 hv, mul_neg_of_neg_of_pos hm' h2]
  let n := m.toNat
  have hnm : (n : ℝ) = m := by
    exact_mod_cast (Int.toNat_of_nonneg hm)
  have comp (y : ℕ) (hy : 0 < (y : ℝ)) :
      log ((y * 2^n : ℕ) : ℝ) = log y + (m : ℝ)*log 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul hy.ne' (by positivity),
      log_pow, hnm]
  refine ⟨i, n, hi, ?_, ?_⟩
  · rw [← comp b hb1] at hlog₀
    have ht := (log_le_log_iff (by positivity) hx).mp hlog₀
    exact_mod_cast ht
  · rw [← comp (b+1) hb2] at hlog₁
    have ht := (log_lt_log_iff hx (by positivity)).mp hlog₁
    exact_mod_cast ht

#print axioms arc
#print axioms room
#print axioms leading
end Winding.Mantissa
