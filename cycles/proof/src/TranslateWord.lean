import TranslateRun
import MantissaOrbit

/-!
# A common bound for every 48-bit leading word

After one odd departure the next input is prime to 3. At any later
starting date the preceding arguments apply without a recurrence or
height assumption. The ordinary theorem includes arbitrarily late
occurrences of every prescribed positive binary word of at most 48 bits.
-/
namespace Winding.Translate
open History History.OpenPath Real
noncomputable section

variable {x a : ℕ → ℕ}

theorem after_first (ho : ∀ i, x i % 2 = 1)
    (ha : ∀ i, 2 ^ a i * x (i+1) = 3*x i + 1)
    (hn : Nonsettling (x 0)) (s : ℕ) (hs : 0 < s) :
    Ray (fun i => x (s+i)) (fun i => a (s+i)) := by
  refine ⟨fun i => ho (s+i),fun i => ha (s+i),?_,?_⟩
  · cases s with
    | zero => omega
    | succ s => exact next_unit (ha s)
  · change Nonsettling (x s)
    rw [← (odd_traversal ho ha s).1]
    exact nonsettling_forward hn _

/-- For an open odd stream, the search may start at any positive odd index. -/
theorem window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ho : ∀ i, x i % 2 = 1) (ha : ∀ i, 2 ^ a i * x (i+1) = 3*x i + 1)
    (hn : Nonsettling (x 0)) (s : ℕ) (hs' : 0 < s) (j : ℤ) :
    ∃ i : ℕ, s ≤ i ∧ i + 1760 < s + shortSpan ∧ ∀ t ≤ 1760,
      ∃ (m : ℤ) (ξ : ℝ), 0 ≤ ξ ∧ ξ < 1.000001 ∧
        log (x (i+t)) / log 2 =
          (j + ((t : ℝ)-1)*P + ξ) / Q + (m : ℝ) := by
  obtain ⟨i,hi,hg⟩ := interval_comb (after_first ho ha hn s hs') hs hm j
  refine ⟨s+i,by omega,by omega,?_⟩
  intro t ht
  rw [Nat.add_assoc]
  exact hg t ht

theorem arc (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (w : ℝ) :
    ∃ (i : ℕ) (m : ℤ), i < wordSpan ∧
      w + Q * (m : ℝ) ≤ phase (x i) ∧
      phase (x i) < w + Q * (m : ℝ) + 2.000000001155 := by
  obtain ⟨i,hi,hr⟩ := schedule h hs hm (n := wordSpan) (d := 0) (by decide) 1
    (by push_cast; exact drift_limits.2.2.1) (by decide) (⌊w⌋ + 1 + P)
  obtain ⟨m,ξ,hl,hu,he⟩ := hr 0 le_rfl
  simp only [Nat.add_zero] at hi he
  refine ⟨i,m,hi,?_,?_⟩
  · push_cast at he ⊢
    linarith only [he,hl,Int.lt_floor_add_one w]
  · push_cast at he ⊢
    linarith only [he,hu,Int.floor_le w]

theorem room (b : ℕ) (hb : 0 < b) (hb' : b < 2^48) :
    phase b + 2.000000001155 ≤ phase (b+1) := by
  let z := (b : ℝ)
  have hz : 0 < z := by unfold z; exact_mod_cast hb
  have hz' : z + 1 ≤ 281474976710656 := by
    unfold z
    exact_mod_cast (show b + 1 ≤ 281474976710656 by omega)
  have hl : 1/(z+1) ≤ log (z+1) - log z := by
    have hh := log_le_sub_one_of_pos (div_pos hz (show 0 < z+1 by positivity))
    rw [log_div hz.ne' (by positivity)] at hh
    have he : 1/(z+1) + z/(z+1) = 1 := by field_simp; ring
    linarith only [he,hh]
  have hl' := one_div_le_one_div_of_le (by positivity : 0 < z+1) hz'
  rw [phase,phase,Nat.cast_add,Nat.cast_one,← le_sub_iff_add_le',← sub_div,le_div_iff₀ ell_pos]
  change 2.000000001155 * ell ≤ log (z+1) - log z
  norm_num [ell,Q]
  linarith only [hl,hl',log_intervals.2.1]

private theorem log_scale (y : ℕ) (m : ℤ) :
    (phase y + Q*(m : ℝ)) * ell = log y + m*log 2 := by
  rw [phase,add_mul,div_mul_cancel₀ _ ell_pos.ne',mul_right_comm (Q : ℝ),
    mul_comm (Q : ℝ) ell,ell_mul,mul_comm (log 2)]

theorem leading (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (b : ℕ) (hb : 0 < b) (hb' : b < 2^48) :
    ∃ i m : ℕ, i < wordSpan ∧ b * 2^m ≤ x i ∧ x i < (b+1) * 2^m := by
  obtain ⟨i,m,hi,hlo,hhi⟩ := arc h hs hm (phase b)
  have hb1 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hb2 : 0 < ((b+1 : ℕ) : ℝ) := by positivity
  have hx := h.pos i
  have hu : phase (x i) < phase (b+1) + Q * (m : ℝ) := by
    rw [add_right_comm] at hhi
    exact hhi.trans_le (add_le_add_left (room b hb hb') _)
  have hlog₀ := mul_le_mul_of_nonneg_right hlo ell_pos.le
  have hlog₁ := mul_lt_mul_of_pos_right hu ell_pos
  rw [log_scale,phase,div_mul_cancel₀ _ ell_pos.ne'] at hlog₀ hlog₁
  have hnonneg : 0 ≤ m := by
    by_contra! hn
    have hn' : (m : ℝ) < 0 := by exact_mod_cast hn
    have hv : ((b+1 : ℕ) : ℝ) ≤ x i := by
      exact_mod_cast (show b+1 ≤ x i by have := h.floor48 hs i; omega)
    linarith only [hlog₁,log_le_log hb2 hv,mul_neg_of_neg_of_pos hn' (log_pos (by norm_num : 1 < (2:ℝ)))]
  let n := m.toNat
  have hnm : (n : ℝ) = m := by exact_mod_cast (Int.toNat_of_nonneg hnonneg)
  have comp (y : ℕ) (hy : 0 < (y : ℝ)) :
      log ((y * 2^n : ℕ) : ℝ) = log y + (m : ℝ)*log 2 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul hy.ne' (by positivity),
      log_pow,hnm]
  refine ⟨i,n,hi,?_,?_⟩
  · rw [← comp b hb1] at hlog₀
    exact_mod_cast (log_le_log_iff (by positivity) hx).mp hlog₀
  · rw [← comp (b+1) hb2] at hlog₁
    exact_mod_cast (log_lt_log_iff hx (by positivity)).mp hlog₁

theorem every_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ho : ∀ i, x i % 2 = 1) (ha : ∀ i, 2 ^ a i * x (i+1) = 3*x i + 1)
    (hn : Nonsettling (x 0)) (s : ℕ) (hs' : 0 < s)
    (b : ℕ) (hb : 0 < b) (hb' : b < 2^48) :
    ∃ i, s ≤ i ∧ i < s + wordSpan ∧ Mantissa.begins (x i) b := by
  obtain ⟨i,m,hi,hl,hu⟩ := leading (after_first ho ha hn s hs') hs hm b hb hb'
  exact ⟨s+i,by omega,by omega,ho _,m,hl,hu⟩

theorem unavoidable (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    {z : ℕ} (hz : 0 < z) (hn : ∀ t : ℕ, ordinary^[t] z ≠ 1)
    (b : ℕ) (hb : 0 < b) (hb' : b < 2^48) (s : ℕ) :
    ∃ t ≥ s, Mantissa.begins (ordinary^[t] z) b := by
  have hp : 0 < ordinary^[s] z := by
    induction s with
    | zero => exact hz
    | succ s ih =>
      rw [Function.iterate_succ_apply',ordinary]
      split <;> omega
  have hno (i : ℕ) : ordinary^[i] (ordinary^[s] z) ≠ 1 := by
    rw [← Function.iterate_add_apply]
    exact hn _
  obtain ⟨x,a,h,r⟩ := Mantissa.odd_stream hs hp hno
  have hr : Ray x a := by
    refine ⟨h.odd,h.step,h.unit 0,?_⟩
    obtain ⟨t,ht⟩ := r 0
    rintro ⟨u,hu⟩
    rw [← ht,← Function.iterate_add_apply] at hu
    exact hno _ hu
  obtain ⟨i,n,_,hl,hu⟩ := leading hr hs hm b hb hb'
  obtain ⟨j,hj⟩ := r i
  exact ⟨j+s,by omega,by rw [Function.iterate_add_apply,hj]; exact ⟨h.odd _,n,hl,hu⟩⟩

#print axioms window
#print axioms arc
#print axioms room
#print axioms leading
#print axioms every_window
#print axioms unavoidable
end
end Winding.Translate
