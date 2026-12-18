import TiltResolution

/-!
# The two endpoint prices, independent of the reset rule

Each quantity here uses the actual segment, including its first
shortcut. There is no bound on the orbit after the terminal date.
-/
namespace Winding.History.OpenPath.ResetPrice
open Shift First FirstTilt Real SlopeOrigin Slope
noncomputable section

variable {x w i n y d k v N : ℕ}

structure Run (x w n k v : ℕ) : Prop where
  big : 2^64 ≤ x
  start : shortcut x = w
  unit : w%3 ≠ 0
  stays : ∀ j ≤ n, x ≤ shortcut^[j] w
  total : oddCount w n + 1 = k
  loss : (v:ℤ) = P * oddCount x (1+n) - (Q:ℤ)*((1+n:ℕ):ℤ)

/-- Extra ticks cover up to 16 incoming and 4096 final odd departures.
They do not grow with the length of the observed path. -/
def margin (x : ℕ) : ℝ := (M:ℝ)*chargeBound x/ell + 4112

def s (w : ℕ) : ℝ := (M:ℝ)*(log ((w:ℝ)-3/2)/ell - B w)

def Z (x w n : ℕ) : ℝ :=
  s w + (M:ℝ) * (log (shortcut^[n] w) - log x) / ell

theorem ticks (hx : 2^64 ≤ x) : margin x < 56650000000000 := by
  have hm := log_intervals.1
  have hp : (2:ℝ)^64 ≤ x := by exact_mod_cast hx
  have h₀ : (0:ℝ)<x := by linarith only [hp]
  have hl : 69/100 < log (2:ℝ) := by linarith only [hm]
  unfold margin chargeBound
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ ell_pos,← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
  norm_num [ell,Q,M]
  linarith only [hp,mul_lt_mul_of_pos_right hl h₀]

theorem nonnegative (h : Run x w n k v) : 0 ≤ s w := by
  have hx := h.big
  have hw : x ≤ w := h.stays 0 (Nat.zero_le _)
  apply mul_nonneg (by norm_num : 0 ≤ (M:ℝ))
  exact sub_nonneg.mpr ((le_div_iff₀ ell_pos).mpr (by
    rw [mul_comm]
    have hb : (B w:ℝ) ≤ (hgt Q w:ℝ) := by exact_mod_cast empty_bound h.unit
    exact (mul_le_mul_of_nonneg_left hb ell_pos.le).trans
      (height_bounds (by omega : 2^48 ≤ w)).1))

theorem preserved (h : Run x w n k v) : s w ≤ Z x w n := by
  have hx := h.big
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h₁ := log_le_log hp
    (show (x:ℝ) ≤ (shortcut^[n] w:ℝ) by exact_mod_cast h.stays n le_rfl)
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (by norm_num : 0 ≤ (M:ℝ)) (sub_nonneg.mpr h₁)) ell_pos.le)

theorem price (h : Run x w n k v) :
    ell * Z x w n ≤ (M:ℝ) * (C w n + log w + 1/(3*(x:ℝ)) +
      ell*((v:ℝ)-(B w:ℝ))) := by
  have hx := h.big
  have hw : x ≤ w := h.stays 0 (Nat.zero_le _)
  have he : log ((w:ℝ)-3/2) ≤ log w := log_le_log
    (shifted_pos (c:=3/2) le_rfl (by omega : 2^48 ≤ w)) (by linarith)
  have hv : (v:ℝ) = (P:ℝ) * oddCount x (1+n) - (Q:ℝ)*((1+n:ℕ):ℝ) := by
    exact_mod_cast h.loss
  have hc := cost_log (by omega : 0 < x) (1+n)
  rw [cost_add x 1 n,Function.iterate_one, Nat.add_comm 1 n,Function.iterate_succ_apply,
      h.start] at hc
  rw [Nat.add_comm 1 n] at hv
  have hfirst := end_charge (w:=x) (i:=1) (by omega : 0 < x)
    (fun j hj => by rw [show j=0 by omega];exact le_rfl)
  rw [Nat.cast_one] at hfirst
  calc
    _ = (M:ℝ) * (log ((w:ℝ)-3/2) - ell * (B w:ℝ) +
        (log (shortcut^[n] w) - log x)) := by
      unfold Z s
      have := ell_pos
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (M:ℝ))
      rw [← hv] at hc
      linarith only [hc,hfirst,he]

theorem old_cost (scan : FiniteWindow.FastMixed)
    (h : Run x w n k v) (hi : i ≤ n) :
    C w n + log w + 1/(3*(x:ℝ)) < ell*((D w i:ℝ)+1)+chargeBound x := by
  have hx := h.big
  have hh : x ≤ w := h.stays 0 (Nat.zero_le _)
  have hl := last_price (n:=n-i) scan hx (unit_forward h.unit i) (fun j hj => by
    rw [← Function.iterate_add_apply]
    exact h.stays _ (by omega))
  have ha := cost_add w i (n-i)
  rw [Nat.add_sub_of_le hi] at ha
  rw [cost_log (by omega : 0<w) i] at ha
  unfold D
  norm_num [P,Q] at ha hl ⊢
  linarith only [ha,hl]

theorem old (scan : FiniteWindow.FastMixed)
    (h : Run x w n k v) (i : ℕ) (hi : i ≤ n) :
    Z x w n < (M:ℝ)*((D w i:ℝ) - B w + 1 + v) + margin x := by
  have hp := price h
  have ho := mul_lt_mul_of_pos_left (old_cost scan h hi) (by norm_num : 0<(M:ℝ))
  apply lt_of_mul_lt_mul_left _ ell_pos.le
  have hm : ell*margin x = (M:ℝ)*chargeBound x + 4112*ell := by
    unfold margin
    have := ell_pos
    field_simp
  rw [mul_add,hm]
  norm_num [M] at hp ho ⊢
  linarith only [hp,ho,ell_pos]

#print axioms ticks
#print axioms nonnegative
#print axioms preserved
#print axioms price
#print axioms old_cost
#print axioms old
end
end Winding.History.OpenPath.ResetPrice
