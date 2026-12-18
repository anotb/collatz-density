import BoundedRun
import CombJoin

/-!
# The j = 1 integer box for the late 112-bit search

The cycle corridor supplies actual departures, including after the box
ends. This permits clearance from any rejoined midpoint, for arbitrarily
many subsequent shortcuts. The interval calculation adapts CombPhase
to the narrower signed error range and uses the scanner's exact endpoints.
-/
namespace Winding.CombLate
open History History.OpenPath Shift Comb Real Finset
open Slope.Bounded (Data Band cycle_corridor q0)

abbrev T : ℕ := 2016
def divisor : ℕ := 1000000000000 * Q
def bottom₁ (B i h : ℕ) : ℕ := numer B i*(divisor+693146487412)/(2*scale i h*divisor)
def top₁ (B i h : ℕ) : ℕ := (numer B i*(divisor+777017989411)-1)/(2*scale i h*divisor)
def JBox (B i h z : ℕ) : Prop := bottom₁ B i h ≤ z/2 ∧ z/2 ≤ top₁ B i h

variable {B i d z h w f g n k N : ℕ} {x a D : ℕ → ℕ} {F G : Table}

private theorem error_bounds (hi : i ≤ 2016) {ξ : ℝ} (hξ : -1/1000000 ≤ ξ) (hξ' : ξ < 121/1000) :
    693146487412/(divisor : ℝ) < ((i : ℝ)-1)*eta + (1+ξ)*ell ∧
    ((i : ℝ)-1)*eta + (1+ξ)*ell < 777017989411/((divisor : ℝ)+777017989411) := by
  have hlo : 693146487412/(divisor : ℝ) < -eta + (1-1/1000000)*ell := by
    norm_num [divisor,eta,ell,P,Q]
    linarith only [log_intervals.1,log_intervals.2.2.1,log_intervals.2.1]
  have hhi : 2015*eta + (1+121/1000)*ell < 777017989411/((divisor : ℝ)+777017989411) := by
    norm_num [divisor,eta,ell,P,Q]
    linarith only [log_intervals.2.1,log_intervals.2.2.1]
  have h₁ : (i : ℝ) ≤ 2016 := by exact_mod_cast hi
  constructor
  · linarith only [hlo,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) eta_pos.le,
      mul_le_mul_of_nonneg_right hξ ell_pos.le]
  · linarith only [hhi,mul_le_mul_of_nonneg_right h₁ eta_pos.le,mul_lt_mul_of_pos_right hξ' ell_pos]

/-- Logarithmic error relative to 2^B * 3^i / (6 * 2^(c_i+h)). -/
def JLevel (B i z h : ℕ) : Prop :=
  ∃ e : ℝ, 693146487412/(divisor : ℝ) < e ∧ e < 777017989411/((divisor : ℝ)+777017989411) ∧
    log z + log 3 + (1+(c i : ℝ)+h)*log 2 =
      (B : ℝ)*log 2 + i*log 3 + e

private theorem error_small {e : ℝ} (hl : 693146487412/(divisor : ℝ) < e)
    (hu : e < 777017989411/((divisor : ℝ)+777017989411)) : 0 < e ∧ e < 1/10 :=
  ⟨lt_trans (by norm_num [divisor,Q]) hl, hu.trans (by norm_num [divisor,Q])⟩

theorem level_of_phase (hi : i ≤ 2016) (hz : 2^48 ≤ z) (hcap : 3*z+1 ≤ 2^B)
    {m : ℤ} {ξ : ℝ} (hξ : -1/1000000 ≤ ξ) (hξ' : ξ < 121/1000)
    (he : Translate.phase z = (1 : ℤ) + ((i : ℝ)-1)*P + (Q : ℝ)*m + ξ) :
    ∃ h < B-49, JLevel B i z h := by
  let D := (B : ℤ) - 1 - (c i : ℤ) - m
  let e := ((i : ℝ)-1)*eta + (1+ξ)*ell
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
    rw [Translate.phase,div_eq_iff ell_pos.ne'] at he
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

theorem JLevel.interval (v : JLevel B i z h) (hz : 0 < z) : JBox B i h z := by
  obtain ⟨e,hl,hu,he⟩ := v
  let A := numer B i
  let C := scale i h
  have ha : 0 < (A : ℝ) := by unfold A numer; positivity
  have hc : 0 < (C : ℝ) := by unfold C scale; positivity
  have hx : 0 < (z : ℝ) := by exact_mod_cast hz
  have hv : 0 < (divisor : ℝ) := by norm_num [divisor,Q]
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
  have hlo : (A : ℝ)*((divisor : ℝ)+693146487412) < (z : ℝ)*C*divisor := by
    have h : ((divisor : ℝ)+693146487412)/divisor < R := by
      rw [add_div,div_self hv.ne']
      linarith only [hl,hlog,log_le_sub_one_of_pos hr]
    rw [show R = (z : ℝ)*C/A by rfl,div_lt_div_iff₀ hv ha] at h
    rwa [mul_comm ((divisor : ℝ)+693146487412)] at h
  have hhi : (z : ℝ)*C*divisor < (A : ℝ)*((divisor : ℝ)+777017989411) := by
    have h : (divisor : ℝ)/((divisor : ℝ)+777017989411) < R⁻¹ := by
      have hs : (divisor : ℝ)/((divisor : ℝ)+777017989411) + 777017989411/((divisor : ℝ)+777017989411) = 1 := by
        rw [← add_div,div_self (by positivity)]
      linarith only [hs,hu,hlog,one_sub_inv_le_log_of_pos hr]
    unfold R at h
    rw [inv_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h
    rwa [mul_comm (divisor : ℝ)] at h
  have hlo' : A*(divisor+693146487412) < z*C*divisor := by exact_mod_cast hlo
  have hhi' : z*C*divisor < A*(divisor+777017989411) := by exact_mod_cast hhi
  have hp : 0 < 2*C*divisor := by unfold C scale divisor Q; positivity
  constructor
  · change A*(divisor+693146487412)/(2*C*divisor) ≤ z/2
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have ht := Nat.mul_le_mul_right (C*divisor) (show z ≤ 2*(z/2+1) by omega)
    rw [show (z/2+1)*(2*C*divisor) = 2*(z/2+1)*(C*divisor) by ring]
    rw [← mul_assoc z C divisor] at ht
    exact hlo'.trans_le ht
  · change z/2 ≤ (A*(divisor+777017989411)-1)/(2*C*divisor)
    apply (Nat.le_div_iff_mul_le hp).mpr
    have ht := Nat.mul_le_mul_right (C*divisor) (show 2*(z/2) ≤ z by omega)
    have hu' : z/2 * (2*C*divisor) < A*(divisor+777017989411) := by
      rw [show z/2 * (2*C*divisor) = 2*(z/2)*(C*divisor) by ring]
      exact ht.trans_lt (by rwa [← mul_assoc])
    omega

theorem JLevel.gap (h₀ : JLevel B i w d) (h₁ : JLevel B (i+1) z f)
    (hp : 0 < w) (hp' : 0 < z) (ha : 2^g*z = 3*w+1) :
    c i+d+g = c (i+1)+f := by
  obtain ⟨u,hul,huh,hu⟩ := h₀
  obtain ⟨v,hvl,hvh,hv⟩ := h₁
  have hw : (0 : ℝ) < w := by exact_mod_cast hp
  have hz : (0 : ℝ) < z := by exact_mod_cast hp'
  have hs : (2 : ℝ)^g*z = 3*w+1 := by exact_mod_cast ha
  have hl : log 3 + log w ≤ g*log 2 + log z := by
    rw [← log_mul (by norm_num) hw.ne',← log_pow,← log_mul (by positivity) hz.ne',hs]
    exact log_le_log (by positivity) (by linarith)
  have hh : g*log 2 + log z ≤ log 3 + log w + 1/3 := by
    have hc := log_le_sub_one_of_pos (show 0 < (3*(w:ℝ)+1)/(3*w) by positivity)
    rw [log_div (by positivity) (by positivity),← hs,log_mul (by positivity) hz.ne',
      log_pow,log_mul (by norm_num) hw.ne',hs] at hc
    have hd : (3*(w:ℝ)+1)/(3*w) ≤ 4/3 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [show (1:ℝ) ≤ w by exact_mod_cast hp])
    linarith only [hc,hd]
  have hu₀ : 0 < u := lt_trans (by norm_num [divisor,Q]) hul
  have hu₁ : u < 1/10 := huh.trans (by norm_num [divisor,Q])
  have hv₀ : 0 < v := lt_trans (by norm_num [divisor,Q]) hvl
  have hv₁ : v < 1/10 := hvh.trans (by norm_num [divisor,Q])
  rw [Nat.cast_add,Nat.cast_one] at hv
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rcases lt_trichotomy (c i+d+g) (c (i+1)+f) with h | h | h
  · have ht : (c i : ℝ)+d+g+1 ≤ (c (i+1) : ℝ)+f := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hu,hv,hl,hv₁,hu₀,mul_le_mul_of_nonneg_right ht h2.le,log_intervals.1]
  · exact h
  · have ht : (c (i+1) : ℝ)+f+1 ≤ (c i : ℝ)+d+g := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hu,hv,hh,hu₁,hv₀,mul_le_mul_of_nonneg_right ht h2.le,log_intervals.1]


structure Original (x a D : ℕ → ℕ) : Prop where
  odd : ∀ i ≤ T, x i%2 = 1
  unit : ∀ i ≤ T, x i%3 ≠ 0
  floor : ∀ i ≤ T, 2^48 ≤ x i
  cap : ∀ i ≤ T, 3*x i + 1 ≤ 2^112
  strict : ∀ i ≤ T, D i < 63
  box : ∀ i ≤ T, JBox 112 i (D i) (x i)
  step : ∀ i < T, 1 ≤ a i ∧ 2^(a i)*x (i+1) = 3*x i+1
  gap : ∀ i < T, c i+D i+a i = c (i+1)+D (i+1)
  uncleared : ∀ i ≤ T, ¬Clear 112 (x i)

theorem of_band {ξ : ℕ → ℝ} (hb : Band x a ξ T 0)
    (hc : ∀ i ≤ T, 3*x i+1 ≤ 2^112)
    (hu : ∀ i ≤ T, x i%3 ≠ 0) (hn : ∀ i ≤ T, ¬Clear 112 (x i)) :
    ∃ D, Original x a D := by
  have hh (i : ℕ) : ∃ h, i ≤ T → h < 63 ∧ JLevel 112 i (x i) h := by
    by_cases hi : i ≤ T
    · obtain ⟨_,hf,hl,hu',m,he⟩ := hb.1 i hi
      have he' : Translate.phase (x i) = (1 : ℤ) + ((i : ℝ)-1)*P + (Q : ℝ)*m + ξ i := by
        rw [Translate.phase,ell,div_div_eq_mul_div,mul_comm (log (x i)),mul_div_assoc]
        rw [Nat.cast_zero,sub_zero] at he
        push_cast
        linarith only [he]
      obtain ⟨h,h₁,h₂⟩ := level_of_phase hi hf (hc i hi) hl hu' he'
      exact ⟨h,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose D hD using hh
  have hp (i : ℕ) (hi : i ≤ T) : 0 < x i := by have := (hb.1 i hi).1; omega
  exact ⟨D,fun i hi => (hb.1 i hi).1,hu,fun i hi => (hb.1 i hi).2.1,hc,fun i hi => (hD i hi).1,
    fun i hi => (hD i hi).2.interval (hp i hi),hb.2,
    fun i hi => (hD i hi.le).2.gap (hD (i+1) hi).2 (hp i hi.le) (hp _ hi) (hb.2 i hi).2,hn⟩

theorem closed_tail (v : Cycle k x a) (ho : ∀ i < k, x i%2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48)
    (hcap : ∀ i < k, 3*x i+1 ≤ 2^112) (i : ℕ) (hi : i < k) : ¬Clear 112 (x i) := by
  obtain ⟨he,_⟩ := on_clock v ho i hi.le
  rintro ⟨j,_,h⟩
  rw [← he,← Function.iterate_add_apply] at h
  rcases h with low | ⟨odd',peak⟩
  · exact low.not_ge (cycle_high v ho hnt hs _)
  · obtain ⟨s,hs',d,hd⟩ := orbit_shape v ho (j+clock i a)
    rw [hd] at odd' peak
    cases d with
    | zero => rw [pow_zero,one_mul] at peak; exact peak.not_ge (hcap _ hs')
    | succ d => rw [pow_succ',mul_assoc] at odd'; omega

/-- Strengthen the band-only corollary by retaining actual cycle membership
until the unlimited-tail statement is established. -/
theorem original (h : Data F G N) (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2^112)
    (hN : 483615333368467 ≤ N) : ∃ x a D, Original x a D := by
  obtain ⟨k,w,s,C,ho,hnt,_,_,ht⟩ := Ordinary.traversal hz hn hr hne
  have hc (i : ℕ) (hi : i < k) : 3*w i+1 ≤ 2^112 := by
    by_contra! hbad
    obtain ⟨j,_,hp⟩ := Peak.ordinary_peak C ho ⟨i,hi,hbad⟩
    obtain ⟨t,ht',he⟩ := ht j
    rw [← he] at hp
    exact hp.not_ge (hmax _ ht')
  obtain ⟨x,a,ξ,hv,hw⟩ := cycle_corridor h C ho hnt (L := T) (u := 0)
    (by decide) (by decide) (by unfold T q0; omega)
  refine ⟨x,a,of_band hv ?_ ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := hw i hi
    rw [he]
    exact hc j hj
  · intro i hi
    obtain ⟨j,hj,he⟩ := hw i hi
    rw [he]
    exact unit_mod_three C hj
  · intro i hi
    obtain ⟨j,hj,he⟩ := hw i hi
    rw [he]
    exact closed_tail C ho hnt h.floor hc j hj

#print axioms level_of_phase
#print axioms JLevel.interval
#print axioms JLevel.gap
#print axioms of_band
#print axioms closed_tail
#print axioms original
end Winding.CombLate
