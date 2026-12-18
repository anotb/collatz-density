import TranslateWord
import Mathlib.Data.Nat.Log

/-!
# From a translated run to the integer intervals of the two-sided search

The phase is j = 2. The lower and upper offsets are respectively
2 * 693146 - 2 and 3 * 693148 + 2, in units of 1 / (1000000 * Q).
-/
namespace Winding.Comb
open Shift History History.OpenPath Translate Real Finset

def stop (B : ℕ) : ℕ := 32*(B-49)
def span (B : ℕ) : ℕ := wordSpan + stop B + 100000
def c (i : ℕ) : ℕ := Nat.log 2 (3^i)
def den : ℕ := 1000000 * Q
def numer (B i : ℕ) : ℕ := 2^B * 3^i
def scale (i h : ℕ) : ℕ := 6*2^(c i+h)

def bottom (B i h : ℕ) : ℕ := numer B i * (den+1386290) / (2*scale i h*den)
def top (B i h : ℕ) : ℕ := (numer B i * (den+2079446) - 1) / (2*scale i h*den)

def Interval (B i h z : ℕ) : Prop := bottom B i h ≤ z/2 ∧ z/2 ≤ top B i h

noncomputable section
variable {x a : ℕ → ℕ} {B i d z h : ℕ}

private theorem drift_1920 : ((wordSpan : ℝ) + 1920 + 600119) * epsilon ≤ 1 := by
  rw [epsilon,← mul_div_assoc,div_le_iff₀ ell_pos]
  norm_num [eta,ell,P,Q,wordSpan]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

/-- Through arbitrary odd offset d ≤ 1920, inclusive. -/
theorem translated (r : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hd : d ≤ 1920) (j : ℤ) :
    ∃ u : ℕ, u+d < wordSpan+d ∧ Run x u d j 1.000001 := by
  have h : (((wordSpan+d : ℕ) : ℝ) + 600119) * epsilon ≤ (1 : ℤ) := by
    have he : 0 ≤ epsilon := (div_pos eta_pos ell_pos).le
    rw [Int.cast_one,Nat.cast_add]
    apply le_trans _ drift_1920
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl (by exact_mod_cast hd)) le_rfl) he
  obtain ⟨u,hu,hr⟩ := schedule r hs hm (d := d) (by unfold V; omega) 1 h
    (by unfold Q V wordSpan; omega) j
  refine ⟨u,hu,?_⟩
  intro s hsd
  obtain ⟨m,ξ,hl,hh,he⟩ := hr s hsd
  exact ⟨m,ξ,hl,hh.trans (by norm_num),he⟩

theorem c_bounds (i : ℕ) : (c i : ℝ)*log 2 ≤ i*log 3 ∧
    (i : ℝ)*log 3 < ((c i : ℝ)+1)*log 2 := by
  have hl : (2 : ℝ)^c i ≤ 3^i := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by positivity : (3 : ℕ)^i ≠ 0))
  have hh : (3 : ℝ)^i < 2^(c i+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^i))
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_lt_log (by positivity) hh
  rw [log_pow,log_pow] at h₁ h₂
  rw [Nat.cast_add,Nat.cast_one] at h₂
  exact ⟨h₁,h₂⟩

private theorem error_bounds (hi : i ≤ 1920) {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ < 1.000001) :
    1386290/(den : ℝ) < ((i : ℝ)-1)*eta + (2+ξ)*ell ∧
    ((i : ℝ)-1)*eta + (2+ξ)*ell < 2079446/((den : ℝ)+2079446) := by
  have hlo : 1386290/(den : ℝ) < -eta + 2*ell := by
    norm_num [den,eta,ell,P,Q]
    linarith only [log_intervals.1,log_intervals.2.2.1,log_intervals.2.1]
  have hhi : 1919*eta + (2+1.000001)*ell < 2079446/((den : ℝ)+2079446) := by
    norm_num [den,eta,ell,P,Q]
    linarith only [log_intervals.2.1,log_intervals.2.2.1]
  have h₁ : (i : ℝ) ≤ 1920 := by exact_mod_cast hi
  constructor
  · linarith only [hlo,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) eta_pos.le,
      mul_nonneg hξ ell_pos.le]
  · linarith only [hhi,mul_le_mul_of_nonneg_right h₁ eta_pos.le,mul_lt_mul_of_pos_right hξ' ell_pos]

/-- Logarithmic error relative to 2^B * 3^i / (6 * 2^(c_i+h)). -/
def Level (B i z h : ℕ) : Prop :=
  ∃ e : ℝ, 1386290/(den : ℝ) < e ∧ e < 2079446/((den : ℝ)+2079446) ∧
    log z + log 3 + (1+(c i : ℝ)+h)*log 2 =
      (B : ℝ)*log 2 + i*log 3 + e

private theorem error_small {e : ℝ} (hl : 1386290/(den : ℝ) < e)
    (hu : e < 2079446/((den : ℝ)+2079446)) : 0 < e ∧ e < 1/10 :=
  ⟨lt_trans (by norm_num [den,Q]) hl, hu.trans (by norm_num [den,Q])⟩

theorem level_of_phase (hi : i ≤ 1920) (hz : 2^48 ≤ z) (hcap : 3*z+1 ≤ 2^B)
    {m : ℤ} {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ < 1.000001)
    (he : phase z = (2 : ℤ) + ((i : ℝ)-1)*P + (Q : ℝ)*m + ξ) :
    ∃ h < B-49, Level B i z h := by
  let D := (B : ℤ) - 1 - (c i : ℤ) - m
  let e := ((i : ℝ)-1)*eta + (2+ξ)*ell
  obtain ⟨hl,hu⟩ := error_bounds hi hξ hξ'
  obtain ⟨he₁,he₂⟩ := error_small hl hu
  have hx : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz' : (3 : ℝ)*z ≤ 2^B := by exact_mod_cast (show 3*z ≤ 2^B by omega)
  have hmax := log_le_log (by positivity) hz'
  have hmin := log_le_log (by positivity) (floor_real hz)
  rw [log_mul (by norm_num) hx.ne',log_pow] at hmax
  rw [log_pow] at hmin
  norm_num at hmin
  have hform : log z + log 3 + (1+(c i : ℝ)+(D : ℝ))*log 2 =
      (B : ℝ)*log 2 + i*log 3 + e := by
    rw [phase,div_eq_iff ell_pos.ne'] at he
    rw [he]
    unfold D e eta
    push_cast
    rw [← ell_mul]
    ring
  obtain ⟨hc,hc'⟩ := c_bounds i
  have hd₀ : 0 ≤ D := by
    by_contra! h
    have hh : (D : ℝ) ≤ -1 := by exact_mod_cast (show D ≤ -1 by omega)
    have ht := mul_le_mul_of_nonneg_right hh (log_pos (by norm_num : (1 : ℝ)<2)).le
    unfold e at hform
    linarith only [hform,hmax,he₁,hc,ht]
  have hd₁ : D < (B : ℤ)-49 := by
    by_contra! h
    have hh : (B : ℝ)-49 ≤ D := by exact_mod_cast h
    have ht := mul_le_mul_of_nonneg_right hh (log_pos (by norm_num : (1 : ℝ)<2)).le
    unfold e at hform
    linarith only [hform,hmin,he₂,hc',ht,log_intervals.2.1,log_intervals.2.2.1]
  refine ⟨D.toNat,by omega,e,hl,hu,?_⟩
  rw [show (D.toNat : ℝ) = D by exact_mod_cast Int.toNat_of_nonneg hd₀]
  exact hform

theorem Level.interval (v : Level B i z h) (hz : 0 < z) : Interval B i h z := by
  obtain ⟨e,hl,hu,he⟩ := v
  let A := numer B i
  let C := scale i h
  have ha : 0 < (A : ℝ) := by unfold A numer; positivity
  have hc : 0 < (C : ℝ) := by unfold C scale; positivity
  have hx : 0 < (z : ℝ) := by exact_mod_cast hz
  have hv : 0 < (den : ℝ) := by norm_num [den,Q]
  let R := (z : ℝ)*C/A
  have hr : 0 < R := by unfold R; positivity
  have hlog : log R = e := by
    unfold R
    rw [log_div (by positivity) ha.ne',log_mul hx.ne' hc.ne']
    unfold A C numer scale
    push_cast
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,show (6 : ℝ) = 3*2 by norm_num,log_mul (by norm_num) (by norm_num),
      Nat.cast_add]
    linarith only [he]
  have hlo : (A : ℝ)*((den : ℝ)+1386290) < (z : ℝ)*C*den := by
    have h : ((den : ℝ)+1386290)/den < R := by
      rw [add_div,div_self hv.ne']
      linarith only [hl,hlog,log_le_sub_one_of_pos hr]
    rw [show R = (z : ℝ)*C/A by rfl,div_lt_div_iff₀ hv ha] at h
    rwa [mul_comm ((den : ℝ)+1386290)] at h
  have hhi : (z : ℝ)*C*den < (A : ℝ)*((den : ℝ)+2079446) := by
    have h : (den : ℝ)/((den : ℝ)+2079446) < R⁻¹ := by
      have hs : (den : ℝ)/((den : ℝ)+2079446) + 2079446/((den : ℝ)+2079446) = 1 := by
        rw [← add_div,div_self (by positivity)]
      linarith only [hs,hu,hlog,one_sub_inv_le_log_of_pos hr]
    unfold R at h
    rw [inv_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h
    rwa [mul_comm (den : ℝ)] at h
  have hlo' : A*(den+1386290) < z*C*den := by exact_mod_cast hlo
  have hhi' : z*C*den < A*(den+2079446) := by exact_mod_cast hhi
  have hp : 0 < 2*C*den := by unfold C scale den Q; positivity
  constructor
  · change A*(den+1386290)/(2*C*den) ≤ z/2
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have ht := Nat.mul_le_mul_right (C*den) (show z ≤ 2*(z/2+1) by omega)
    rw [show (z/2+1)*(2*C*den) = 2*(z/2+1)*(C*den) by ring]
    rw [← mul_assoc z C den] at ht
    exact hlo'.trans_le ht
  · change z/2 ≤ (A*(den+2079446)-1)/(2*C*den)
    apply (Nat.le_div_iff_mul_le hp).mpr
    have ht := Nat.mul_le_mul_right (C*den) (show 2*(z/2) ≤ z by omega)
    have hu' : z/2 * (2*C*den) < A*(den+2079446) := by
      rw [show z/2 * (2*C*den) = 2*(z/2)*(C*den) by ring]
      exact ht.trans_lt (by rwa [← mul_assoc])
    omega

#print axioms translated
#print axioms level_of_phase
#print axioms Level.interval
end
end Winding.Comb
