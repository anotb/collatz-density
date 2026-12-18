module

public import Std

@[expose] public section

/-!
# A period bound for the ordinary Collatz map

The input from the computation is a single inequality between the numbers
of halvings and odd steps. Everything from that inequality to the period
bound is proved here using natural numbers.
-/

set_option autoImplicit false

namespace Collatz

def step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1

def after : Nat → Nat → Nat
  | x, 0 => x
  | x, n + 1 => after (step x) n

def oddSteps : Nat → Nat → Nat
  | _, 0 => 0
  | x, n + 1 => if x % 2 = 0 then oddSteps (step x) n else oddSteps (step x) n + 1

private theorem odd_le (x n : Nat) : oddSteps x n ≤ n := by
  induction n generalizing x with
  | zero => simp [oddSteps]
  | succ n ih =>
    have := ih (step x)
    rw [oddSteps]
    split <;> omega

/-- Each odd step contributes a positive additive term. -/
private theorem growth (x n : Nat) :
    x * 3 ^ oddSteps x n + oddSteps x n ≤ after x n * 2 ^ (n - oddSteps x n) := by
  induction n generalizing x with
  | zero => simp [oddSteps, after]
  | succ n ih =>
    have h := ih (step x)
    rw [after, oddSteps]
    split
    · next he =>
      have hx : x = step x * 2 := by
        simp only [step, ite_eq_left he]
        omega
      have hn := odd_le (step x) n
      rw [show n + 1 - oddSteps (step x) n = n - oddSteps (step x) n + 1 by omega,
          Nat.pow_succ, ← Nat.mul_assoc]
      have hx' := congrArg (fun u => u * 3 ^ oddSteps (step x) n) hx
      rw [Nat.mul_right_comm (step x)] at hx'
      omega
    · next ho =>
      generalize heq : step x = y at *
      have hy : y = 3 * x + 1 := by rw [← heq, step, ite_eq_right ho]
      have hp : 0 < 3 ^ oddSteps y n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ, Nat.succ_sub_succ_eq_sub, ← Nat.mul_assoc, Nat.mul_right_comm x,
          Nat.mul_comm x 3]
      have hx := congrArg (fun u => u * 3 ^ oddSteps y n) hy
      rw [Nat.add_mul, Nat.one_mul] at hx
      omega

/- A lower bound for scale * 3^k / 2^h. Each round reads one bit of
both exponents, starting at the high end. Every division rounds down. -/
private def scale : Nat := 2 ^ 128

private def lower : Nat → Nat → Nat → Nat
  | 0, _, h => if h = 0 then scale else 0
  | n + 1, k, h => (lower n (k / 2) (h / 2)) ^ 2 * 3 ^ (k % 2) / (scale * 2 ^ (h % 2))

private theorem lower_ok (n k h : Nat) :
    lower n k h * 2 ^ h ≤ scale * 3 ^ k := by
  induction n generalizing k h with
  | zero =>
    simp only [lower]
    split
    · next hh =>
      rw [hh, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    · simp
  | succ n ih =>
    have sq := Nat.pow_le_pow_left (ih (k / 2) (h / 2)) 2
    apply Nat.le_of_mul_le_mul_left (c := scale) _ (by decide)
    calc
      _ = (lower (n + 1) k h * (scale * 2 ^ (h % 2))) * (2 ^ (h / 2)) ^ 2 := by
        have ht : (2 : Nat) ^ h = 2 ^ (h % 2) * (2 ^ (h / 2)) ^ 2 := by
          rw [← Nat.pow_mul, ← Nat.pow_add, show h % 2 + h / 2 * 2 = h by omega]
        rw [ht]
        ac_rfl
      _ ≤ ((lower n (k / 2) (h / 2)) ^ 2 * 3 ^ (k % 2)) * (2 ^ (h / 2)) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (lower n (k / 2) (h / 2) * 2 ^ (h / 2)) ^ 2 * 3 ^ (k % 2) := by
        rw [Nat.mul_pow, Nat.mul_right_comm]
      _ ≤ (scale * 3 ^ (k / 2)) ^ 2 * 3 ^ (k % 2) := Nat.mul_le_mul_right _ sq
      _ = scale * (scale * 3 ^ k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
            show k / 2 * 2 + k % 2 = k by omega, Nat.pow_two, Nat.mul_assoc]

private theorem comparePowers : 2 ^ 766512153894657 ≤ (3 : Nat) ^ 483615324366283 := by
  have cert : scale ≤ lower 50 483615324366283 766512153894657 := by decide +kernel
  have h := lower_ok 50 483615324366283 766512153894657
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ cert) h) (by decide)

private theorem slope {k h p q : Nat} (a : 3 ^ k < (2 : Nat) ^ h)
    (b : 2 ^ p ≤ (3 : Nat) ^ q) (hq : q ≠ 0) : k * p < h * q := by
  apply Nat.lt_of_not_ge
  intro e
  have l := Nat.pow_le_pow_right (n := 2) (by decide) e
  rw [Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul] at l
  have m := Nat.pow_le_pow_left b k
  rw [← Nat.pow_mul 3, Nat.mul_comm q, Nat.pow_mul 3] at m
  exact Nat.not_lt_of_ge (Nat.le_trans l m) (Nat.pow_lt_pow_left a hq)

/-- The two fractions are neighbours. Cross multiplication gives the bounds. -/
theorem counts (k h : Nat)
    (lo : k * 766512153894657 < h * 483615324366283)
    (hi : h * 4300088629776831 ≤ k * 6815479227973696) :
    4300088629776831 ≤ k ∧ 6815479227973696 ≤ h ∧ 11115567857750527 ≤ k + h := by
  have h₁ := Nat.mul_le_mul_left 4300088629776831 (Nat.succ_le_of_lt lo)
  have h₂ := Nat.mul_le_mul_left 483615324366283 hi
  omega

/-- The scan supplies the inequality on the halving count. -/
theorem period {x n : Nat} (hn : 0 < n) (closed : after x n = x)
    (bound : (n - oddSteps x n) * 4300088629776831 ≤ oddSteps x n * 6815479227973696) :
    4300088629776831 ≤ oddSteps x n ∧
    6815479227973696 ≤ n - oddSteps x n ∧
    11115567857750527 ≤ n := by
  have h := growth x n
  rw [closed] at h
  have a : 3 ^ oddSteps x n < (2 : Nat) ^ (n - oddSteps x n) :=
    Nat.lt_of_mul_lt_mul_left (a := x) (by omega)
  have hle := odd_le x n
  have hc := counts _ _ (slope a comparePowers (by decide)) bound
  omega

end Collatz
