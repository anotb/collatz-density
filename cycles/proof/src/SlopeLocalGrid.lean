import SlopeGrid
import LocalPlane

/-!
# The sliding bound with both certified lookup tables

The row uses only the three integer columns, with the ordinary and
history predicates and the optional stronger local prices mixed freely.
The threshold validity hypotheses are discharged by the imported tables.
-/
namespace Winding.SlopeProducts
open Shift History History.OpenPath

def ReturnedLocal (T : ℕ → ℕ) : Prop :=
  ∀ z < Slope.count, ∀ b, 47 ≤ b → b < 101 →
    let m := sample (upper T z) b
    OldCell m ∨ NewCell Eval.head.get m ∨ Slope.LocalCell Eval.head.get Slope.local12 m

variable {T : ℕ → ℕ}

theorem local_scan (ht : Factors T) (hr : ReturnedLocal T) :
    Slope.LocalMixed Eval.head.get Slope.local12 := by
  intro z hz
  have hu := row_mantissa ht hz
  exact ⟨upper T z,hu.1,hu.2,hr z hz⟩

theorem period_local {z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hc : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (hr : ReturnedLocal T) :
    2364675509923947 ≤ n ∧
    914781359212850 ≤ Ordinary.oddVisits z n ∧
    1449894150711097 ≤ n - Ordinary.oddVisits z n ∧
    (Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947 ∨
       1345947394059417 ≤ Ordinary.oddVisits z n) := by
  obtain ⟨k,x,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hc hne
  have hlow : (766512153894657 : ℝ) * Real.log 2 ≤ 483615324366283 * Real.log 3 := by
    linarith only [log_intervals.2.1,log_intervals.2.2.1]
  have hl : (k:ℤ)*766512153894657 < (clock k a:ℤ)*483615324366283 :=
    lower_rate C (by decide) hlow
  have hu := Slope.strict97_local C ho hnt hs Eval.head_valid hm Slope.local12_valid
    (local_scan ht hr)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Slope.next_clock hl hu
  omega

#print axioms local_scan
#print axioms period_local
end Winding.SlopeProducts
