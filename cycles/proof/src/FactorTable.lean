import FactorColumns
import ProductContinuation

/-!
# The concrete 262,144-entry array and the scan implications

The factor identity is unconditional. The two external scans and descent
floor remain assumptions. The 112-bit peak additionally uses the late tests.
-/
namespace Winding.SlopeProducts.Cert
open Shift History History.OpenPath Slope.Bounded Comb CombLate

def table (j : ℕ) : ℕ :=
  if j < W then lowCol.get j
  else if j < 2*W then midCol.get (j-W)
  else highCol.get (j-2*W)

private theorem reduce_mul (x i : ℕ) :
    ((x%R)*i)%R = (x*i)%R := by
  rw [Nat.mul_mod (x%R),Nat.mod_mod,← Nat.mul_mod]

private theorem phase_low (i : ℕ) : phase start lowStep i = low i := by
  change (B₀ + (A%R)*i)%R = (A*i+B₀)%R
  rw [Nat.add_comm,← Nat.mod_add_mod ((A%R)*i),reduce_mul,Nat.mod_add_mod]

private theorem phase_mid (i : ℕ) : phase first midStep i = mid i := by
  change (0 + (A*W%R)*i)%R = (A*W*i)%R
  rw [Nat.zero_add,reduce_mul]

private theorem phase_high (i : ℕ) : phase first highStep i = high i := by
  change (0 + (A*(W*W)%R)*i)%R = (A*(W*W)*i)%R
  rw [Nat.zero_add,reduce_mul]

theorem factors : Factors table := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [table,ite_eq_left hi,← phase_low]
    exact low_entries i hi
  · intro i hi
    have h₁ : ¬ W+i < W := by omega
    have h₂ : W+i < 2*W := by omega
    rw [table,ite_eq_right h₁,ite_eq_left h₂,Nat.add_sub_cancel_left,← phase_mid]
    exact mid_entries i hi
  intro i hi
  have h₁ : ¬ 2*W+i < W := by omega
  have h₂ : ¬ 2*W+i < 2*W := by omega
  rw [table,ite_eq_right h₁,ite_eq_right h₂,Nat.add_sub_cancel_left,← phase_high]
  exact high_entries i hi

theorem concrete_row {z : ℕ} (hz : z < Slope.count) :
    upper table z < 2^128 ∧ Mantissa Slope.denom.toNat (Slope.row z) (upper table z) :=
  row_mantissa factors hz

/-- A job is one half-open interval and the chosen transport at each row. -/
structure Job where
  lo : ℕ
  hi : ℕ
  via : ℕ → Continuation.Transport

def Job.piece (d : Job) : Piece := Pieces.prices d.lo d.hi

def Job.returned (d : Job) : Prop :=
  d.hi ≤ Slope.count ∧ Continuation.Returns table d.via d.lo d.hi

variable {L : List Job} {N z n : ℕ} {cut : Cuts} {age : Ages} {F : Costs}

theorem returned_pieces (hr : ∀ d ∈ L, Job.returned d) :
    ∀ p ∈ L.map Job.piece, Pieces.ReturnedPiece table p := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  exact Continuation.original_piece factors (hr d hd).1 (hr d hd).2

theorem finite_data (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d) :
    Data Eval.head.get Slope.local12 N :=
  Pieces.product_data hs hm factors h (returned_pieces hr)

theorem peak112 (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^112 < ordinary^[t] z :=
  wrapped_peak (finite_data hs hm h hr) hN ha hc hf hw hz hn he hne

theorem window112 (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : Nonsettling z) (s : ℕ) (hp : 0 < s) :
    ∃ t, s ≤ Ordinary.oddVisits z t ∧ Ordinary.oddVisits z t < s+7254229865596261 ∧
      ordinary^[t] z % 2 = 1 ∧ 2^112 < ordinary^[t+1] z :=
  wrapped_window_fast (finite_data hs hm h hr) hN ha hc hf hw hz hn s hp

theorem length_threshold (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 550000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, 1032894234233834536877092828827 < ordinary^[t] z :=
  ordinary_bounds (finite_data hs hm h hr) hN hz hn he hne

theorem full_length (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Job.piece) 550000006000017)
    (hr : ∀ d ∈ L, Job.returned d)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, 1032894234233834536877092828827 < ordinary^[t] z :=
  length_threshold hs hm h hr (by decide) hz hn he hne

#print axioms factors
#print axioms concrete_row
#print axioms returned_pieces
#print axioms finite_data
#print axioms peak112
#print axioms window112
#print axioms length_threshold
#print axioms full_length
end Winding.SlopeProducts.Cert
