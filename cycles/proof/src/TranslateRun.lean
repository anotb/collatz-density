import TranslateCost
import MantissaWalk

/-!
# Translated runs on the 97-bit grid

The residue that starts the search can be prescribed before examining
the path. The same interval for the error works at every date and for
all choices of the residue.
-/
namespace Winding.Translate
open History History.OpenPath Real
noncomputable section

abbrev V : ℤ := 52449289519716
abbrev U : ℤ := 83130157078217
abbrev shortSpan : ℕ := 483615324368043
abbrev longSpan : ℕ := 588513903405715
abbrev longRun : ℕ := 52449289519716
abbrev wordSpan : ℕ := 483615324366283

theorem inverse : P * V = (Q : ℤ) * U + 1 := by decide

/-- Inverting the odd rotation gives an integer walk increasing by at
most one. Its last passage of a prescribed level leaves a flat interval
for the original nonincreasing integer sequence. -/
theorem track (k : ℕ → ℤ) (dec : ∀ i, k (i+1) ≤ k i)
    {n d : ℕ} (hd : (d : ℤ) ≤ V)
    (cost : V * k 0 + Q + d ≤ V * k n + n) (j : ℤ) :
    ∃ (i : ℕ) (m : ℤ), i + d < n ∧
      k i + P * i = j + Q * m ∧ ∀ s ≤ d, k (i+s) = k i := by
  have hv : 0 < V := by decide
  let w := fun i : ℕ => V * k i + (i : ℤ)
  have hw (i : ℕ) : w (i+1) ≤ w i + 1 := by
    have := mul_le_mul_of_nonneg_left (dec i) hv.le
    dsimp only [w]
    omega
  let l := w 0 + (V * j - w 0) % Q
  have endbound : l + (d : ℤ) < w n := by
    have hlo := Int.emod_lt_of_pos (V * j - w 0) (by decide : 0 < (Q : ℤ))
    dsimp only [l, w] at *
    omega
  obtain ⟨i,hi,eq,last⟩ := Mantissa.last_le w n l hw
    (le_add_of_nonneg_right (Int.emod_nonneg _ (by decide : (Q : ℤ) ≠ 0))) (by omega)
  have hsteps (s : ℕ) : w (i+s) ≤ l + s := by
    induction s with
    | zero => simpa using eq.le
    | succ s ih =>
      rw [← Nat.add_assoc]
      have := hw (i+s)
      omega
  have hs : i + d < n := by
    have := hsteps (n - i)
    rw [Nat.add_sub_of_le hi.le] at this
    omega
  have flat (s : ℕ) (h : s ≤ d) : k (i+s) = k i := by
    by_cases hz : s = 0
    · simp [hz]
    have hh := last (i+s) (by omega) (by omega)
    have h' := hsteps s
    dsimp only [w] at hh h' eq
    apply le_antisymm
    · exact le_of_mul_le_mul_left (by omega : V * k (i+s) ≤ V * k i) hv
    · by_contra! hn
      have := mul_le_mul_of_nonneg_left (show k (i+s) + 1 ≤ k i by omega) hv.le
      rw [mul_add,mul_one] at this
      omega
  let c := (V * j - w 0) / Q
  have lift : V * k i + (i : ℤ) = V * j - Q * c := by
    rw [show V * k i + (i : ℤ) = w i by rfl, eq]
    dsimp only [l,c]
    have := Int.emod_add_mul_ediv (V * j - w 0) Q
    omega
  refine ⟨i,U * (j - k i) - P * c,hs,?_,flat⟩
  rw [show (i : ℤ) = V * j - Q * c - V * k i by omega]
  rw [mul_sub,mul_sub,← mul_assoc,inverse,← mul_assoc P V,inverse]
  ring

theorem drift_limits :
    ((shortSpan : ℝ) + 600119) * epsilon ≤ 1 ∧
    ((longSpan : ℝ) + 600119) * epsilon ≤ 2 ∧
    ((wordSpan : ℝ) + 600119) * epsilon ≤ 1 ∧
    600119 * epsilon < 0.000000001155 := by
  have he := ell_pos
  have hu := log_intervals.2.1
  have hl := log_intervals.2.2.1
  refine ⟨?_,?_,?_,?_⟩ <;>
    rw [epsilon,← mul_div_assoc] <;>
    first | rw [div_le_iff₀ he] | rw [div_lt_iff₀ he]
  all_goals
    norm_num [eta,ell,P,Q,shortSpan,longSpan,wordSpan]
    linarith only [hu,hl]

/-- A signed lift avoids natural-number subtraction at date zero. -/
def Run (x : ℕ → ℕ) (i d : ℕ) (j : ℤ) (width : ℝ) : Prop :=
  ∀ s ≤ d, ∃ (m : ℤ) (ξ : ℝ), 0 ≤ ξ ∧ ξ < width ∧
    phase (x (i+s)) = (j : ℝ) + ((s : ℝ) - 1) * P + (Q : ℝ) * m + ξ

variable {x a : ℕ → ℕ}

theorem schedule (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    {n d : ℕ} (hd : (d : ℤ) ≤ V) (c : ℤ)
    (hc : ((n : ℝ) + 600119) * epsilon ≤ c)
    (ht : (Q : ℤ) + d + V * c ≤ n) (j : ℤ) :
    ∃ i : ℕ, i + d < n ∧ Run x i d j 1.000000001155 := by
  have hb := mul_le_mul_of_nonneg_left (drop_bound h hs hm n c hc) (by decide : 0 ≤ V)
  rw [mul_add] at hb
  obtain ⟨i,m,hi,ht',hf⟩ := track (K x a) (record_dec _) (n := n) hd (by omega) (j-P)
  refine ⟨i,hi,?_⟩
  intro s hsd
  have hl := raw_lower h hs (i+s)
  have hu := raw_upper h hs hm (i+s)
  rw [hf s hsd] at hl hu
  refine ⟨m - (clock (i+s) a : ℤ),raw x a (i+s) - K x a i,sub_nonneg.mpr hl,?_,?_⟩
  · linarith only [hu,drift_limits.2.2.2]
  have he := congrArg (Int.cast : ℤ → ℝ) ht'
  unfold raw
  push_cast at he ⊢
  linarith only [he]

/-- The common interval required by the two-sided search, including
the date s = 0 with phase j - P. -/
theorem interval_comb (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (j : ℤ) :
    ∃ i : ℕ, i + 1760 < shortSpan ∧ ∀ s ≤ 1760,
      ∃ (m : ℤ) (ξ : ℝ), 0 ≤ ξ ∧ ξ < 1.000001 ∧
        log (x (i+s)) / log 2 =
          (j + ((s : ℝ)-1)*P + ξ) / Q + (m : ℝ) := by
  obtain ⟨i,hi,hr⟩ := schedule h hs hm (n := shortSpan) (d := 1760) (by decide) 1
    (by push_cast; exact drift_limits.1) (by decide) j
  refine ⟨i,hi,?_⟩
  intro s hsd
  obtain ⟨m,ξ,hl,hu,he⟩ := hr s hsd
  refine ⟨m,ξ,hl,hu.trans (by norm_num),?_⟩
  rw [phase,ell,div_div_eq_mul_div] at he
  have hq := Qpos
  rw [← sub_eq_iff_eq_add,eq_div_iff hq.ne',sub_mul,div_mul_eq_mul_div]
  linarith only [he]

theorem long_schedule (h : Ray x a) (hs : SmallDescent 48)
    (hm : Mixed 97 Q Eval.head.get) (j : ℤ) :
    ∃ i : ℕ, i + longRun < longSpan ∧ Run x i longRun j 1.000000001155 :=
  schedule h hs hm (by decide) 2 (by push_cast; exact drift_limits.2.1) (by decide) j

#print axioms track
#print axioms drift_limits
#print axioms schedule
#print axioms interval_comb
#print axioms long_schedule
end
end Winding.Translate
