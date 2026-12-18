import OpenPrice

/-!
# Two bounds for the incoming-history potential

The empty competitor gives the logarithmic saving at the initial
point. A minimizing path loses at most 1642 at the other endpoint.
-/
namespace Winding.History.OpenPath
open Shift Real
noncomputable section

variable {x y w d : ℕ}

theorem floor_real (hx : 2^48 ≤ x) : (2:ℝ)^48 ≤ x := by exact_mod_cast hx

theorem height_bounds (hx : 2^48 ≤ x) :
    ell * (hgt Q x : ℝ) ≤ log ((x : ℝ) - 3/2) ∧
    log ((x : ℝ) - 3/2) < ell * ((hgt Q x : ℝ) + 1) := by
  have hgrid (j : ℤ) : log (grid Q j) = ell * j := by
    rw [grid, log_rpow (by norm_num), Int.cast_natCast,ell]
    ring
  have hh := height_spec (q := Q) (c := 3/2) le_rfl (by decide) hx
  have hl := log_le_log (grid_pos _ _) hh.1
  have hu := log_lt_log (shifted_pos (c := 3/2) le_rfl hx) hh.2
  change log (grid Q (hgt Q x)) ≤ _ at hl
  change _ < log (grid Q (hgt Q x + 1)) at hu
  rw [hgrid] at hl
  rw [hgrid,Int.cast_add,Int.cast_one] at hu
  exact ⟨hl,hu⟩

theorem empty_bound (hx : x%3 ≠ 0) : B x ≤ hgt Q x := by
  have hp : Path 16 x x 0 := ⟨hx,by decide,rfl⟩
  have h := best_le (hgt Q) P Q hp
  simpa only [B,score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero] using h

theorem potential_upper (hx : x%3 ≠ 0) (hf : 2^48 ≤ x) :
    potential x ≤ ell + log (1 - 3/(2*(x:ℝ))) := by
  have hpos : (0 : ℝ) < x := by linarith only [floor_real hf]
  have hshift := shifted_pos (c := 3/2) le_rfl hf
  have h : (B x : ℝ) ≤ hgt Q x := by exact_mod_cast empty_bound hx
  have he : (1:ℝ) - 3/(2*x) = ((x:ℝ)-3/2)/x := by field_simp
  rw [he,log_div hshift.ne' hpos.ne',potential]
  calc
    _ = ell + (ell * (B x : ℝ) - log x) := by ring
    _ ≤ _ := add_le_add le_rfl (sub_le_sub
      ((mul_le_mul_of_nonneg_left h ell_pos.le).trans (height_bounds hf).1) le_rfl)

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

theorem best_lower (hs : SmallDescent 48) (hw : w%3 ≠ 0) (hf : High w) :
    log ((w:ℝ)-1642) < ell * ((B w:ℝ) + 1) := by
  obtain ⟨y,d,ho,hb⟩ := best_spec (hgt Q) P Q 16 hw
  have hfy : 2^48 ≤ y := high_before hs ho.1.1 ho.1.2.2 hf 0
  have he : (B w:ℝ) = (hgt Q y:ℝ) + (P:ℝ) * oddCount y d - Q * (d:ℝ) := by
    change B w = hgt Q y + P * oddCount y d - Q * (d:ℤ) at hb
    exact_mod_cast hb
  have he₁ : log 3 ≤ (P:ℝ) * ell := sub_nonneg.mp eta_pos.le
  rw [he]
  calc
    _ ≤ oddCount y d * log 3 + log ((y:ℝ)-3/2) - d * log 2 :=
      (le_sub_iff_add_le).mpr (log_loss ho.1 (hf 0))
    _ < oddCount y d * ((P:ℝ)*ell) + ell * ((hgt Q y:ℝ)+1) - d * log 2 :=
      sub_lt_sub_right (add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)) (height_bounds hfy).2) _
    _ = _ := by rw [← ell_mul]; ring

theorem potential_lower (hs : SmallDescent 48) (hw : w%3 ≠ 0) (hf : High w) :
    -potential w < 1650/(w:ℝ) := by
  have hF : (2:ℝ)^48 ≤ w := floor_real (hf 0)
  have hw' : (0:ℝ) < w := by linarith only [hF]
  have hs' : 0 < (w:ℝ)-1642 := by linarith only [hF]
  calc
    _ < log w - log ((w:ℝ)-1642) := by
      unfold potential
      linarith only [best_lower hs hw hf]
    _ = log ((w:ℝ)/((w:ℝ)-1642)) := (log_div hw'.ne' hs'.ne').symm
    _ ≤ (w:ℝ)/((w:ℝ)-1642)-1 := log_le_sub_one_of_pos (by positivity)
    _ = 1642/((w:ℝ)-1642) := by field_simp; ring
    _ < 1650/(w:ℝ) := by
      rw [div_lt_div_iff₀ hs' hw']
      linarith only [hF]

#print axioms height_bounds
#print axioms empty_bound
#print axioms potential_upper
#print axioms best_lower
#print axioms potential_lower
end
end Winding.History.OpenPath
