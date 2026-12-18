import OpenReturn

/-!
# Exact logarithmic cost on the shortcut clock

The correction g is paid only at odd inputs. The drift C is measured
from the original input and is additive under concatenation.
-/
namespace Winding.History.OpenPath
open Finset Shift Real
noncomputable section

def ell : ℝ := log 2 / Q
def eta : ℝ := (P : ℝ) * ell - log 3
def g (x : ℕ) : ℝ := if x%2 = 1 then log (1 + 1/(3*(x:ℝ))) else 0
def C (x i : ℕ) : ℝ :=
  (∑ t ∈ range i, g (shortcut^[t] x)) - eta * oddCount x i
def potential (x : ℕ) : ℝ := ell * ((B x : ℝ) + 1) - log x
def excessAt (x i : ℕ) : ℝ := C x i - potential x

theorem Qpos : (0 : ℝ) < Q := by norm_num [Q]
theorem ell_pos : 0 < ell := div_pos (log_pos (by norm_num)) Qpos
theorem ell_mul : ell * Q = log 2 := div_mul_cancel₀ _ Qpos.ne'

theorem eta_pos : 0 < eta := by
  have h := cap97
  unfold Cap at h
  have hq : (0 : ℝ) < ((Q : ℤ) : ℝ) := by exact_mod_cast (show 0 < Q by decide)
  have hd : 0 < excess P Q := pos_of_mul_pos_right
    ((by positivity : 0 < 5 * ((Q : ℤ) : ℝ)).trans h) (by positivity)
  unfold excess at hd
  rw [eta,ell,← mul_div_assoc,sub_pos,lt_div_iff₀ Qpos]
  rw [Int.cast_natCast] at hd
  linarith only [hd]

theorem g_nonneg (x : ℕ) : 0 ≤ g x := by
  unfold g
  split
  · exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · exact le_rfl

theorem odd_charge {x : ℕ} (ho : x%2 = 1) : 1/(3*(x:ℝ)+1) ≤ g x := by
  have hx : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [g,ite_eq_left ho]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  apply le_of_eq
  rw [show 1 + 1/(3*(x:ℝ)) = (3*x+1)/(3*x) by field_simp, inv_div]
  field_simp
  ring

theorem positive_iterates {x : ℕ} (hx : 0 < x) (i : ℕ) :
    0 < shortcut^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply',shortcut]
    split <;> omega

theorem log_step {x : ℕ} (hx : 0 < x) :
    log (shortcut x) = log x + ((x%2 : ℕ) : ℝ) * log 3 - log 2 + g x := by
  have hr : (0 : ℝ) < x := by exact_mod_cast hx
  have he := shortcut_eq x
  by_cases ho : x%2 = 1
  · rw [ho,pow_one] at he
    have h₂ : 2 * (shortcut x : ℝ) = 3*x + 1 := by exact_mod_cast he
    have hh : (shortcut x : ℝ) = 3*x * (1 + 1/(3*(x:ℝ))) / 2 := by
      rw [mul_add, mul_one, mul_one_div_cancel (by positivity : 3*(x:ℝ) ≠ 0)]
      linarith only [h₂]
    rw [hh,g,ite_eq_left ho,ho,Nat.cast_one,log_div (by positivity) (by norm_num),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) hr.ne']
    ring
  · have hz : x%2 = 0 := by omega
    rw [hz,pow_zero,one_mul,add_zero] at he
    have h₂ : 2 * (shortcut x : ℝ) = x := by exact_mod_cast he
    have hh : (shortcut x : ℝ) = (x:ℝ)/2 := by linarith only [h₂]
    rw [hh,g,ite_eq_right ho,hz,Nat.cast_zero,log_div hr.ne' (by norm_num)]
    ring

theorem cost_log {x : ℕ} (hx : 0 < x) (i : ℕ) :
    C x i = log (shortcut^[i] x) - log x -
      ell * ((P : ℝ)*oddCount x i - (Q : ℝ)*i) := by
  induction i with
  | zero => simp [C]
  | succ i ih =>
    unfold C at ih ⊢
    rw [sum_range_succ, oddCount_succ, Function.iterate_succ_apply',
      log_step (positive_iterates hx i), Nat.cast_add, Nat.cast_succ i]
    unfold eta at ih ⊢
    linarith only [ih,ell_mul]

theorem cost_add (x i j : ℕ) : C x (i+j) = C x i + C (shortcut^[i] x) j := by
  have hp : (∑ t ∈ range j, g (shortcut^[i+t] x)) =
      ∑ t ∈ range j, g (shortcut^[t] (shortcut^[i] x)) := by
    apply sum_congr rfl
    intro t _
    rw [Nat.add_comm i t, Function.iterate_add_apply]
  unfold C
  rw [sum_range_add,hp,oddCount_add,Nat.cast_add]
  ring

theorem odd_bound (x i : ℕ) : oddCount x i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [oddCount_succ]; omega

theorem cost_loss (x i : ℕ) : -(i : ℝ)*eta ≤ C x i := by
  have h₀ : 0 ≤ ∑ t ∈ range i, g (shortcut^[t] x) :=
    sum_nonneg (fun _ _ => g_nonneg _)
  have h₁ : (oddCount x i : ℝ) ≤ i := by exact_mod_cast odd_bound x i
  unfold C
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ eta_pos.le]

#print axioms eta_pos
#print axioms odd_charge
#print axioms cost_log
#print axioms cost_add
#print axioms cost_loss
end
end Winding.History.OpenPath
