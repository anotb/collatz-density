import LeadJobs
import CycleBound

/- Local binding of the compact public arithmetic proof to the production scan. -/
namespace Winding.SlopeProducts.Deadline.Eighth.Left.Receipt

open Shift History History.OpenPath Slope.Bounded
open Slope.Bounded.Eight (RowsFrom Rows8 cycle_rate_from)
open Mix (Block)
open Mix.Lead (origin count table)
open Finset

theorem states (x n : ℕ) : Collatz.after x n = ordinary^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Collatz.after, ih, Function.iterate_succ_apply]
    rfl

theorem visits (x n : ℕ) : Collatz.oddSteps x n = Ordinary.oddVisits x n := by
  induction n generalizing x with
  | zero => simp [Collatz.oddSteps, Ordinary.oddVisits]
  | succ n ih =>
    have hs : Collatz.step x = ordinary x := rfl
    rw [Collatz.oddSteps, ih, hs]
    have hh : Ordinary.oddVisits x (n+1) = Ordinary.oddVisits (ordinary x) n + x%2 := by
      simp only [Ordinary.oddVisits, Finset.sum_range_succ', Function.iterate_succ_apply,
        Function.iterate_zero_apply]
    rw [hh]
    split <;> omega

abbrev Via := ℕ → Continuation.Transport

def pack (v : Via) : ℕ → List ℕ → List Cert.Job
  | _, [] => []
  | a, w :: ws => ⟨a,a+w,v⟩ :: pack v (a+w) ws

theorem full (v : Via) (a : ℕ) (ws : List ℕ) :
    Pieces.Adjacent a ((pack v a ws).map Cert.Job.piece) (a + ws.sum) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    simp only [pack, List.map_cons, Cert.Job.piece, Pieces.prices, Pieces.Adjacent,
      List.sum_cons, ← Nat.add_assoc]
    exact ⟨trivial, Nat.le_add_right a w, ih (a+w)⟩

abbrev sizes (rs : List (ℕ × ℕ)) := rs.flatMap fun u => List.replicate u.1 u.2

def w1 := sizes [(170,549755813888),(354,1099511627776),(1,929728774803),
  (25,549755813888),(1,169782852973),(47,1099511627776),(1,793947925905)]
def w2 := sizes [(193,549755813888),(1,549749813871),(403,1099511627776),(1,244192112017)]
def w3 := sizes [(500,1099511627776),(1,244185611999)]
def w4 := sizes [(500,1099511627776),(1,244186112000)]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem batches :
    w1.length = 599 ∧ w2.length = 598 ∧ w3.length = 501 ∧ w4.length = 501 ∧
    0 + w1.sum = Slope.count ∧ 6000017 + w2.sum = Slope.count ∧
    6000017 + w3.sum = 550000005500016 ∧ 5500016 + w4.sum = 550000005500016 := by
  decide +kernel

/-- The input jobs are indexed by the dispatch choices, independently of the device names. -/
structure Good (v₁ v₂ v₃ v₄ : Via) (m₀ m : Mode) : Prop where
  small : SmallDescent 64
  first : Executed97
  second : ∀ d ∈ pack v₁ 0 w1, Tilt.Executed [] d
  third : ∀ d ∈ pack v₂ 6000017 w2, Translated.Executed [] d
  fourth : ∀ d ∈ pack v₃ 6000017 w3, Tripled.Executed [] d
  fifth : ∀ d ∈ pack v₄ 5500016 w4, Quadrupled.Executed [] d
  sixth : ∀ p < 295, Executed [] (make m₀ p)
  last : ∀ b p, p < parts b → Executed8 b [] (Eighth.make m b p)

variable {v₁ v₂ v₃ v₄ : Via} {m₀ m : Mode} {z n : ℕ}

theorem upper_from_checks (g : Good v₁ v₂ v₃ v₄ m₀ m)
    (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    (n - Collatz.oddSteps z n) * 4300088629776831 ≤ Collatz.oddSteps z n * 6815479227973696 := by
  obtain ⟨_,_,_,_,e1,e2,e3,e4⟩ := batches
  obtain ⟨floor48,small⟩ := Slope.Bounded.Eight.of_descent g.small
  have a1 := full v₁ 0 w1
  have a2 := full v₂ 6000017 w2
  have a3 := full v₃ 6000017 w3
  have a4 := full v₄ 5500016 w4
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  have hr₀ := (Quadrupled.all4096 g.first a1 g.second a2 g.third a3 g.fourth a4 g.fifth).2
  have h₀ := Quadrupled.cycle_data g.first hr₀ floor48
  have hv : Tilt.TailsValid [] := by simp [Tilt.TailsValid]
  have hd : Tilt.budget [] ≤ 100000 := by decide
  have ha : ∀ q ∈ schedule m₀ 295, Executed [] q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact g.sixth p (List.mem_range.mp hp)
  have hb : ∀ b q, q ∈ Eighth.schedule m b (parts b) → Executed8 b [] q := by
    intro b q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact g.last b p (List.mem_range.mp hp)
  have hh := rows8 (tails := fun _ => []) (fun _ => hv) (fun _ => hd) (Eighth.complete m) hb
  have hx := joined hv hd (complete m₀) ha hh
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  have h := cycle_rate_from h₀ (by decide : origin + 0 + 16 ≤ 2200000005500016)
    (by decide) hx small C ho hnt
  rw [visits,hodd,← he,Nat.add_sub_cancel_left]
  norm_num [Slope.Bounded.Eight.period,Slope.Bounded.Eight.steps] at h
  exact_mod_cast h

theorem bound (g : Good v₁ v₂ v₃ v₄ m₀ m)
    (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  rw [← visits]
  exact Collatz.period hn ((states z n).trans hr) (upper_from_checks g hz hn hr hne)

#print axioms batches
#print axioms upper_from_checks
#print axioms bound
end Winding.SlopeProducts.Deadline.Eighth.Left.Receipt
