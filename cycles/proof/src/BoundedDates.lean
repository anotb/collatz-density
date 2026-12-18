import BoundedClock

/-! Odd dates on an infinite ray and their exact integer phase. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x i j u n : ℕ} {K : ℤ}

private theorem halving (hh : oddCount x j = 0) :
    2^j * shortcut^[j] x = x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddCount_succ] at hh
    have he : shortcut^[j] x % 2 = 0 := by omega
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc,shortcut_eq,he,pow_zero,one_mul,
      add_zero]
    exact ih (by omega)

theorem odd_dates (hf : High x) :
    ∃ τ : ℕ → ℕ, (∀ n, oddCount x (τ n) = n ∧ shortcut^[τ n] x % 2 = 1) ∧
      ∀ n, 1 ≤ τ (n+1) - τ n ∧
        2^(τ (n+1) - τ n) * shortcut^[τ (n+1)] x = 3*shortcut^[τ n] x + 1 := by
  have aux (n : ℕ) : ∃ i, oddCount x i = n ∧ shortcut^[i] x % 2 = 1 := by
    obtain ⟨j,hj⟩ := odd_at hf n
    obtain ⟨a,ho,_,he⟩ := first_odd (lt_of_lt_of_le (by decide) (hf j) : 0 < shortcut^[j] x)
    refine ⟨j+a,?_,?_⟩
    · rw [oddCount_add,hj,he,add_zero]
    rw [Nat.add_comm,Function.iterate_add_apply,ho]
  choose τ hτ using aux
  refine ⟨τ,hτ,?_⟩
  intro n
  have lt : τ n < τ (n+1) := by
    by_contra! hbad
    have := odd_mono x hbad
    rw [(hτ n).1,(hτ (n+1)).1] at this
    omega
  let d := τ (n+1) - (τ n+1)
  have he : (τ n+1) + d = τ (n+1) := by unfold d; omega
  have hc := oddCount_add x (τ n+1) d
  rw [he,oddCount_succ,(hτ n).1,(hτ n).2,(hτ (n+1)).1] at hc
  have hv := halving (show oddCount (shortcut^[τ n+1] x) d = 0 by omega)
  have hx := shortcut_eq (shortcut^[τ n] x)
  rw [(hτ n).2,pow_one] at hx
  have hh : shortcut^[τ (n+1)] x = shortcut^[d] (shortcut^[τ n+1] x) := by
    rw [← he,Nat.add_comm,Function.iterate_add_apply]
  refine ⟨by omega,?_⟩
  rw [show τ (n+1)-τ n = d+1 by omega,hh,pow_succ',mul_assoc,hv,
      Function.iterate_succ_apply',hx]

/-- Phase identity with signed real subtraction, including i = 0. -/
theorem phase (hal : (Q:ℤ) ∣ K) (hu : u ≤ 100000000000)
    (hj : oddCount x j = q0 - 1 - u + i) :
    ∃ z : ℤ,
      (Q:ℝ) * (log (shortcut^[j] x) / log 2) -
        (((i:ℝ)-1-u)*P + 1 + (b x j - K)) = (Q:ℝ)*z := by
  obtain ⟨e,he⟩ := hal
  have he' : (K:ℝ) = Q * (e:ℝ) := by exact_mod_cast he
  have hp : (P:ℝ) * q0 = 1 + Q * (p0:ℝ) := by norm_num [P,Q,p0,q0]
  have hj' : (oddCount x j:ℝ) = (q0:ℝ) - 1 - u + i := by
    rw [hj,Nat.cast_add,Nat.cast_sub (by unfold q0; omega),Nat.cast_sub (by decide),
      Nat.cast_one]
  have ht : log (shortcut^[j] x) / ell = Q * (log (shortcut^[j] x) / log 2) := by
    rw [ell,div_div_eq_mul_div]
    ring
  refine ⟨e+p0-j,?_⟩
  rw [b,he',hj',ht,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  linarith only [hp]

/-- Consecutive odd departures, with the upper endpoint included. -/
def Band (v a : ℕ → ℕ) (ξ : ℕ → ℝ) (L u : ℕ) : Prop :=
  (∀ i ≤ L, v i % 2 = 1 ∧ 2^48 ≤ v i ∧ -1/1000000 ≤ ξ i ∧ ξ i < 121/1000 ∧
      ∃ z : ℤ, (Q:ℝ) * (log (v i) / log 2) -
        (((i:ℝ)-1-u)*P + 1 + ξ i) = (Q:ℝ)*z) ∧
  ∀ i < L, 1 ≤ a i ∧ 2^(a i) * v (i+1) = 3*v i + 1

def Corridor (w : ℕ → ℕ) (k L u : ℕ) : Prop :=
  ∃ v a ξ, Band v a ξ L u ∧ ∀ i ≤ L, ∃ d < k, v i = w d

#print axioms odd_dates
#print axioms phase
end
end Winding.Slope.Bounded
