import ShiftOffset

/-!
# The terminal price of a moving cut

Any contact after 300 trillion odd departures lies at least half
a coarse grid step below the upper edge. The only logarithmic loss
is that of an incoming path of length at most 16.
-/
namespace Winding.History.OpenPath.FirstTilt
open Shift First Real SlopeOrigin
noncomputable section

variable {x w i n y d : ℕ}

open Slope
variable {a : ℕ}

-- The same short-word estimate as in FiniteReturn, before rounding
-- to the coarser grid.
private theorem word_loss (y : ℕ) (hd : d ≤ 16) :
    2*offset y d + 3*coeff y d ≤ 3284*2^d := by
  have hh : ∀ n : Fin 17, 5*3^n.val ≤ (3286:ℕ)*2^n.val := by decide +kernel
  have hp : 5*3^d ≤ 3286*2^d := hh ⟨d,by omega⟩
  obtain ⟨ha,hb⟩ := word_bounds y d
  omega

private theorem log_loss (hp : Path 16 w y d) (hf : 2^48 ≤ w) :
    log ((w:ℝ)-1642) + d * log 2 ≤
      oddCount y d * log 3 + log ((y:ℝ)-3/2) := by
  have hw : 0 < (w:ℝ)-1642 := by linarith only [floor_real hf]
  have ht : (2:ℝ)^d * w = (3:ℝ)^oddCount y d * y + offset y d := by
    rw [← hp.2.2]
    exact_mod_cast affine y d
  have hc : (2:ℝ)*offset y d + 3*3^oddCount y d ≤ 3284*2^d := by
    have h := word_loss y hp.2.1
    unfold coeff at h
    exact_mod_cast h
  have h : (2:ℝ)^d * ((w:ℝ)-1642) ≤ 3^oddCount y d * ((y:ℝ)-3/2) := by
    linarith only [ht,hc]
  have hy : 0 < (y:ℝ)-3/2 :=
    pos_of_mul_pos_right ((by positivity : 0 < (2:ℝ)^d * ((w:ℝ)-1642)).trans_le h)
      (by positivity)
  have a := log_le_log (by positivity) h
  rw [log_mul (by positivity) hw.ne',log_mul (by positivity) hy.ne',log_pow,log_pow] at a
  linarith only [a]


theorem log_pad (hp : Path 16 w y d) (hf : 2^48 ≤ w) :
    log w < log ((y:ℝ)-3/2) + oddCount y d * ((P:ℝ)*ell) -
      d * log 2 + 1650/(w:ℝ) := by
  have hF := floor_real hf
  have hw' : 0 < (w:ℝ) := by linarith only [hF]
  have hs' : 0 < (w:ℝ)-1642 := by linarith only [hF]
  have hl : log w - log ((w:ℝ)-1642) < 1650/(w:ℝ) := by
    calc
      _ = log ((w:ℝ)/((w:ℝ)-1642)) := (log_div hw'.ne' hs'.ne').symm
      _ ≤ (w:ℝ)/((w:ℝ)-1642)-1 := log_le_sub_one_of_pos (by positivity)
      _ = 1642/((w:ℝ)-1642) := by field_simp; ring
      _ < 1650/(w:ℝ) := by
        rw [div_lt_div_iff₀ hs' hw']
        linarith only [hF]
  have hη : log (3:ℝ) ≤ (P:ℝ)*ell := (sub_pos.mp eta_pos).le
  have hm : (oddCount y d:ℝ)*log 3 ≤ oddCount y d*((P:ℝ)*ell) :=
    mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg (oddCount y d))
  have ha := log_loss hp hf
  norm_num [P] at hm ⊢
  linarith only [hl,ha,hm]

theorem fine_round (y : ℕ) :
    (M:ℝ)*log ((y:ℝ)-3/2) < ell*((hgt denom y:ℝ)+1) := by
  have hr := Int.lt_floor_add_one ((denom:ℝ)*log ((y:ℝ)-3/2)/log 2)
  have h := mul_lt_mul_of_pos_left hr ell_pos
  change _ < ell*((⌊(denom:ℝ)*log ((y:ℝ)-3/2)/log 2⌋:ℤ)+1 : ℝ)
  convert h using 1
  unfold ell denom
  push_cast
  have h₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  field_simp

theorem half_step (hc : Short.Below w (plane (B w) a) i y d)
    (hj : 300000000000000 ≤ oddCount w i) :
    2 * (hgt denom y + 1 + M*P*oddCount y d - denom*d +
      denom*i - M*P*oddCount w i) ≤ M * (2*B w + 1) := by
  have he := hc.2
  have hd : oddCount y d ≤ 16 := (odd_bound y d).trans hc.1.2.1
  norm_num [plane,score,Slope.slope,budget,M,denom,P,Q] at he ⊢
  omega

theorem late_price (h : Stretch x w n) (hi : i ≤ n)
    (hc : Short.Below w (plane (B w) a) i y d)
    (hj : 300000000000000 ≤ oddCount w i) :
    C w i < ell/2 + 1650/(x:ℝ) := by
  have hx := h.big
  have h₀ : x ≤ w := h.stays 0 (Nat.zero_le _)
  have hi' := h.stays i hi
  have ht := log_pad hc.1 (by omega)
  have hs := fine_round y
  have he : (2:ℝ) * ((hgt denom y:ℝ) + 1 + (M:ℝ)*P*oddCount y d - (denom:ℝ)*d +
      (denom:ℝ)*i - (M:ℝ)*P*oddCount w i) ≤ (M:ℝ) * (2*(B w:ℝ) + 1) := by
    exact_mod_cast half_step hc hj
  have hr := mul_le_mul_of_nonneg_left he ell_pos.le
  have hw := empty h.unit (by omega)
  have hu : 1650/(shortcut^[i] w:ℝ) ≤ 1650/(x:ℝ) := div_le_div_of_nonneg_left
    (by norm_num) (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hi')
  rw [cost_log (by omega : 0<w)]
  rw [← ell_mul] at ht
  norm_num [denom,M,P,Q] at ht hs hr ⊢
  linarith only [ht,hs,hr,hw,hu]

#print axioms log_pad
#print axioms fine_round
#print axioms half_step
#print axioms late_price
end
end Winding.History.OpenPath.FirstTilt
