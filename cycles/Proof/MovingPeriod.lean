module

public import Proof.MovingSweep
public import Proof.OrdinaryBounds

@[expose] public section

/-!
# The next possible ordinary period

The additional segment removes the endpoint, including its multiples.
The two neighbouring rational bounds are now both strict.
-/
namespace Winding.Slope
open Shift History History.OpenPath Real

theorem next_clock {k n : ℕ}
    (hl : (k:ℤ)*766512153894657 < (n:ℤ)*483615324366283)
    (hu : (n:ℤ)*Q < (k:ℤ)*P) :
    914781359212850 ≤ k ∧ 1449894150711097 ≤ n ∧
    2364675509923947 ≤ k+n ∧
    (k = 914781359212850 ∧ n = 1449894150711097 ∨ 1345947394059417 ≤ k) := by
  let a := (n:ℤ)*483615324366283 - (k:ℤ)*766512153894657
  let b := (k:ℤ)*P - (n:ℤ)*Q
  have hx : (k:ℤ) = Q*a + 483615324366283*b := by
    dsimp only [a,b,P,Q]
    norm_num
    ring
  have hy : (n:ℤ) = P*a + 766512153894657*b := by
    dsimp only [a,b,P,Q]
    norm_num
    ring
  have ha : 1 ≤ a := by unfold a; omega
  have hb : 1 ≤ b := by unfold b; omega
  clear hl hu
  clear_value a b
  norm_num [P,Q] at hx hy
  rcases (show a = 1 ∧ b = 1 ∨ 2 ≤ a ∨ 2 ≤ b by omega) with ⟨rfl,rfl⟩|h|h <;> omega

theorem longer_return {z n : ℕ} {F : Table} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hs : SmallDescent 48) (hv : Valid 16 F) (hm : Mixed 97 Q F)
    (hg : Scanned F) :
    2364675509923947 ≤ n ∧
    914781359212850 ≤ Ordinary.oddVisits z n ∧
    1449894150711097 ≤ n - Ordinary.oddVisits z n ∧
    (Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947 ∨
       1345947394059417 ≤ Ordinary.oddVisits z n) := by
  obtain ⟨k,x,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  have hlow : (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 := by
    linarith only [hu₂,hl₃]
  have hl : (k:ℤ)*766512153894657 < (clock k a:ℤ)*483615324366283 :=
    lower_rate C (by decide) hlow
  obtain ⟨h1,h2,h3,h4⟩ := next_clock hl (strict97 C ho hnt hs hv hm hg)
  omega

end Winding.Slope
