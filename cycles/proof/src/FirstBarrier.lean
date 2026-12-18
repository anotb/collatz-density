import FirstResolution
import SlopeOrigin

/-!
# A barrier on a path ending one or more whole grid steps up

After the initial odd step let w be the next input and use its
transported integer B w as the origin. A late positive excess forces
every incoming price to stay above this same integer.
-/
namespace Winding.History.OpenPath.FirstTilt
open Shift First Real SlopeOrigin
noncomputable section

variable {x w i n y d : ℕ}

structure Stretch (x w n : ℕ) : Prop where
  big : 2^64 ≤ x
  unit : w%3 ≠ 0
  stays : ∀ i ≤ n, x ≤ shortcut^[i] w
  rise : ell ≤ C w n + 1/(3*(x:ℝ))

def chargeBound (x : ℕ) : ℝ := (4950+4096+1)/(3*(x:ℝ))

theorem small_charge (hx : 2^64 ≤ x) : chargeBound x < ell/8 := by
  have hp : (2:ℝ)^64 ≤ x := by exact_mod_cast hx
  have hp' : (0:ℝ)<x := by linarith only [hp]
  have hl : 69/100 < log (2:ℝ) := by linarith only [log_intervals.1]
  unfold chargeBound ell Q
  rw [div_lt_iff₀ (by positivity)]
  have h := mul_lt_mul_of_pos_right hl hp'
  linarith only [h,hp]

theorem empty (hw : w%3 ≠ 0) (hf : 2^48 ≤ w) :
    ell * (B w:ℝ) ≤ log w := by
  have hl : (B w:ℝ) ≤ (hgt Q w:ℝ) := by exact_mod_cast empty_bound hw
  exact (mul_le_mul_of_nonneg_left hl ell_pos.le).trans
    ((height_bounds hf).1.trans (log_le_log (shifted_pos (c:=3/2) le_rfl hf)
      (by linarith)))

/-- The integer prices on this segment can be compared even when
fewer than 4096 shortcuts remain. -/
theorem last_price (scan : FiniteWindow.FastMixed)
    (hx : 2^64 ≤ x) (hw : w%3 ≠ 0) (hs : ∀ j ≤ n, x ≤ shortcut^[j] w) :
    C w n + log w + 1/(3*(x:ℝ)) <
      ell * ((B w:ℝ)+1) + chargeBound x := by
  have hw' : x ≤ w := hs 0 (Nat.zero_le _)
  obtain ⟨j,hj,hf,hg⟩ := last_good (by decide : 120 ≤ 4096) (short_rule scan) hw
    (t:=n) (fun a ha => (by omega : 2^60 ≤ x).trans (hs a ha))
  let v := shortcut^[j] w
  have hv : x ≤ v := hs j hj
  have hh : (B v:ℝ) ≤ (B w:ℝ)+(P:ℝ)*oddCount w j - (Q:ℝ)*j := by
    change B v ≤ B w + P * oddCount w j - Q * (j:ℤ) at hg
    exact_mod_cast hg
  have hv' := end_rule v (unit_forward hw j) (by omega)
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have h₀ : 1650/(v:ℝ) ≤ 1650/(x:ℝ) := div_le_div_of_nonneg_left
    (by norm_num) hp (by exact_mod_cast hv)
  have h₁ : C w j + log w < ell*((B w:ℝ)+1) + 1650/(x:ℝ) := by
    rw [cost_log (by omega : 0<w)]
    unfold potential at hv'
    rw [show shortcut^[j] w = v from rfl]
    calc
      _ = log v - ell*((P:ℝ)*oddCount w j - (Q:ℝ)*j) := by ring
      _ < (ell*((B v:ℝ) + 1) + 1650/(x:ℝ)) -
            ell*((P:ℝ)*oddCount w j - (Q:ℝ)*j) :=
        sub_lt_sub_right (by linarith only [hv',h₀]) _
      _ ≤ (ell*((B w:ℝ) + (P:ℝ)*oddCount w j - (Q:ℝ)*j + 1) + 1650/(x:ℝ)) -
            ell*((P:ℝ)*oddCount w j - (Q:ℝ)*j) :=
        sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add hh le_rfl) ell_pos.le) le_rfl) le_rfl
      _ = _ := by ring
  have h₂ := end_charge (w:=v) (i:=n-j) (by omega : 0 < x) (fun a ha => by
    unfold v
    rw [← Function.iterate_add_apply]
    exact hs _ (by omega))
  have h₃ : ((n-j:ℕ):ℝ)/(3*x) ≤ 4096/(3*x) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show n-j ≤ 4096 by omega))
      (by positivity)
  have hh' := cost_add w j (n-j)
  rw [Nat.add_sub_of_le hj] at hh'
  have he : chargeBound x = 1650/(x:ℝ)+4096/(3*x)+1/(3*x) := by
    unfold chargeBound
    field_simp
    ring
  rw [he]
  unfold v at h₂
  linarith only [h₁,h₂,h₃,hh']

theorem above_barrier (scan : FiniteWindow.FastMixed)
    (h : Stretch x w n) (hi : i ≤ n) :
    log w < ell * (D w i : ℝ) + chargeBound x := by
  have hx := h.big
  have hh : x ≤ w := h.stays 0 (Nat.zero_le _)
  have hl := last_price (n:=n-i) scan hx (unit_forward h.unit i) (fun j hj => by
    rw [← Function.iterate_add_apply]
    exact h.stays _ (by omega))
  have ha := cost_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at ha
  rw [cost_log (by omega : 0<w) i] at ha
  unfold D
  norm_num [P,Q] at ha ⊢
  linarith only [h.rise,ha,hl]

theorem origin (scan : FiniteWindow.FastMixed) (h : Stretch x w n) :
    log w < ell * (B w:ℝ) + chargeBound x := by
  simpa only [D, Function.iterate_zero_apply,Nat.cast_zero,oddCount_zero,mul_zero,
    add_zero, sub_zero] using above_barrier scan h (Nat.zero_le n)

theorem level (scan : FiniteWindow.FastMixed)
    (h : Stretch x w n) (hi : i ≤ n) : B w ≤ D w i := by
  have hx := h.big
  have hw : x ≤ w := h.stays 0 (Nat.zero_le _)
  by_contra! hh
  have hd : (D w i:ℝ)+1 ≤ (B w:ℝ) := by exact_mod_cast (show D w i + 1 ≤ B w by omega)
  have hs := small_charge hx
  linarith only [above_barrier scan h hi,empty h.unit (by omega),hs,
    ell_pos,mul_le_mul_of_nonneg_left hd ell_pos.le]

theorem strip (hx : 2^64 ≤ x) (hf : Failure x (1+n))
    (hr : (1:ℤ) ≤ (Q:ℤ)*(1+n) - P*oddCount x (1+n)) :
    Stretch x (shortcut x) n := by
  have hs := hf.2.2.2
  refine ⟨hx,start_unit hf.1 hf.2.1 hs,?_,?_⟩
  · intro i hi
    rw [← Function.iterate_succ_apply]
    exact hs _ (by omega)
  have x0 : 0 < x := by omega
  have ht : log x ≤ log (shortcut^[1+n] x) :=
    log_le_log (by exact_mod_cast x0) (by exact_mod_cast hs (1+n) le_rfl)
  have hr' : (1:ℝ) ≤ (Q:ℝ)*(1+n) - (P:ℝ)*oddCount x (1+n) := by exact_mod_cast hr
  have hc := cost_log x0 (1+n)
  rw [cost_add,Function.iterate_one] at hc
  norm_num [P,Q] at hc hr'
  have hh := end_charge (w:=x) (i:=1) x0 (fun j hj => hs j (by omega))
  rw [Nat.cast_one] at hh
  linarith only [ht,hc,hh,mul_le_mul_of_nonneg_left hr' ell_pos.le]

#print axioms small_charge
#print axioms last_price
#print axioms above_barrier
#print axioms origin
#print axioms level
#print axioms strip
end
end Winding.History.OpenPath.FirstTilt
