import ResetBounds
import ResetScans

/-! The signed reset estimate on a concrete stripped segment. -/
namespace Winding.History.OpenPath.Reset
open Slope SlopeOrigin Shift Real
noncomputable section

variable {w n k v N : ℕ} {s Z R : ℝ}

/-- Only the two logarithmic estimates and initial strip data remain
in addition to the two finite grid conditions. -/
theorem resolve (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w)
    (hk : oddCount w n + 1 = k)
    (hs : s = (M:ℝ)*(log ((w:ℝ)-3/2)/ell - B w))
    (hs0 : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : ∀ i ≤ n, Z < (M:ℝ)*((D w i:ℝ) - B w + 1 + v) + R)
    (hfine : ∀ L a : ℤ, ∀ i ≤ n, n < i+4096 →
      Short.Contact w (line L a) i →
      Z < (M:ℝ)*((L:ℝ) - B w + v) + budget - a - k + R) :
    k < v*914781359212850 + 2*Q ∧
    (k = v*914781359212850 + Q →
      ∃ l : ℤ, (l = 0 ∨ l = max 0 (budget - Q - origin (B w)) ∨
        l = budget - origin (B w)) ∧ (l:ℝ) ≤ s ∧ Z < (l:ℝ) + R) := by
  have h := scan_rules scan rows hN hw hf
  have h₀ : D w 0 = B w := by simp [D]
  exact h.resolve h₀ (fun _ => enter_empty hw hs) hk hs0 hZ hR hold hfine

/-- The placement also carries the specific old witness or terminal fine contact. -/
theorem placement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N)
    (hw : w%3 ≠ 0) (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w)
    (hk : oddCount w n + 1 = k)
    (hs : s = (M:ℝ)*(log ((w:ℝ)-3/2)/ell - B w))
    (hs0 : 0 ≤ s)
    (hold : ∀ i ≤ n, Z < (M:ℝ)*((D w i:ℝ) - B w + 1 + v) + R)
    (hfine : ∀ L a : ℤ, ∀ i ≤ n, n < i+4096 →
      Short.Contact w (line L a) i →
      Z < (M:ℝ)*((L:ℝ) - B w + v) + budget - a - k + R)
    (hp : k = v*914781359212850 + Q) :
    ∃ a l : ℤ, Choice (B w) s a ∧ Allowed (B w) l ∧ (l:ℝ) ≤ s ∧ Z < (l:ℝ)+R ∧
      ((l = 0 ∧ ∃ i ≤ n, D w i < B w-v) ∨
       (l = max 0 (budget - Q - a) ∧ ∃ i ≤ n, n < i+4096 ∧
         Short.Contact w (line (B w-v) (a-period*v)) i)) := by
  have h := scan_rules scan rows hN hw hf
  have h₀ : D w 0 = B w := by simp [D]
  exact h.placement h₀ (fun _ => enter_empty hw hs) hk hs0 hold hfine hp

theorem gap {u : ℕ} (hk : k = 431166034846567*u + 483615324366283*v)
    (h : k < v*914781359212850 + 2*Q) :
    (u:ℤ) - v ≤ 1 ∧ ((u:ℤ) - v = 1 ↔ k = v*914781359212850 + Q) := by
  unfold Q at h ⊢
  omega

theorem clocks {u t : ℕ} (hk : k = 431166034846567*u + 483615324366283*v)
    (ht : t = 683381996816440*u + 766512153894657*v)
    (h : k < v*914781359212850 + 2*Q) :
    914781359212850*(t:ℤ) - 1449894150711097*k ≤ 1 ∧
    (914781359212850*(t:ℤ) - 1449894150711097*k = 1 ↔ k = v*914781359212850 + Q) := by
  have he : 914781359212850*(t:ℤ) - 1449894150711097*k = (u:ℤ)-v := by
    rw [ht,hk]
    push_cast
    ring
  rw [he]
  exact gap hk h

#print axioms resolve
#print axioms placement
#print axioms gap
#print axioms clocks
end
end Winding.History.OpenPath.Reset
