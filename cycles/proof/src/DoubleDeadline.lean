import DoubleRows
import TiltDeadline

/-!
# Bounded clearance across both parts of the moving grid

The second table is addressed by local z, starting at 6000017.
Double.concrete_row supplies the mantissa of the physical row z + shift.
Every retry or listed residual starts at the original decoded input.
-/
namespace Winding.SlopeProducts.Deadline.Translated
open Shift History History.OpenPath History.OpenPath.FiniteWindow
open Continuation Slope.Short

/-- A translated local-price interval, with optional original-input tails. -/
def Executed (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ Slope.count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
    accepted (job.via z) (upper Double.table z) d →
      Tilt.Done ts (job.via z) (source (upper Double.table z) d).x

variable {ts us : List Tilt.Tail} {L J : List Cert.Job} {D N : ℕ} {job : Cert.Job}

/-- Without residuals, each accepted original input must pass one of the two tests. -/
theorem no_tails (job : Cert.Job) :
    Executed [] job ↔
      job.hi ≤ Slope.count ∧
      ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
        accepted (job.via z) (upper Double.table z) d →
          let x := (source (upper Double.table z) d).x
          Primary 64 x ∨ Tilt.Secondary (job.via z) x := by
  simp only [Executed,Tilt.no_tails]

theorem recover (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (he : Executed ts job) : Double.returned job := by
  refine ⟨he.1,?_⟩
  intro z hl hu d hd' ha
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (he.2 z hl hu d hd' ha)
  exact ⟨j,hj.trans hd,hc⟩

/-- The first grid supplies all overlapping rows. The translated jobs supply
the rest, with a separate upper bound on any residual walk. -/
theorem extend (h₀ : RowsWithin D Eval.head.get Slope.local12 Slope.count)
    (hv : Tilt.TailsValid us) (hd : Tilt.budget us ≤ D)
    (ha : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (he : ∀ q ∈ J, Executed us q) :
    RowsWithin D Eval.head.get Slope.local12 (Double.shift + N) := by
  intro t ht
  by_cases hold : t < Slope.count
  · exact h₀ t hold
  let z := t - Double.shift
  have hs : Slope.count = Double.shift + 6000017 := by decide
  have hz : z + Double.shift = t := by unfold z; omega
  have hl : 6000017 ≤ z := by omega
  have hu : z < N := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha hl hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hlim,hret⟩ := he q hq
  obtain ⟨hf,hm⟩ := Double.concrete_row (hhi.trans_le hlim)
  rw [hz] at hm
  refine ⟨upper Double.table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have test := (accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (hret z hlo hhi (100-b) (by omega) test)
  rw [source_eq hb hb'] at hc
  exact ⟨j,hj.trans hd,hc⟩

/-- A shared ceiling, with independent lists of checked residuals on the two parts. -/
theorem both_by (h97 : Executed97)
    (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ D)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed ts d)
    (hw : Tilt.TailsValid us) (hb : Tilt.budget us ≤ D)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (heJ : ∀ d ∈ J, Executed us d) :
    MixedWithin D 97 Q Eval.head.get ∧
    RowsWithin D Eval.head.get Slope.local12 (Double.shift + N) := by
  obtain ⟨hm,hr⟩ := Tilt.both h97 hv hd hL heL
  exact ⟨hm,extend hr hw hb hJ heJ⟩

theorem prefix2048 (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (heJ : ∀ d ∈ J, Executed [] d) :
    MixedWithin 2048 97 Q Eval.head.get ∧
    RowsWithin 2048 Eval.head.get Slope.local12 (Double.shift + N) := by
  obtain ⟨hm,hr⟩ := Tilt.both2048 h97 hL heL
  exact ⟨hm,extend hr (us := []) (by simp [Tilt.TailsValid]) le_rfl hJ heJ⟩

theorem prefix4096 (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (heJ : ∀ d ∈ J, Executed [] d) :
    FastMixed ∧ RowsWithin 4096 Eval.head.get Slope.local12 (Double.shift + N) :=
  ⟨fast_mixed h97,(prefix2048 h97 hL heL hJ heJ).2.weaken (by decide) le_rfl⟩

theorem both2048 (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Executed [] d) :
    MixedWithin 2048 97 Q Eval.head.get ∧
    RowsWithin 2048 Eval.head.get Slope.local12 1100000006000017 :=
  prefix2048 h97 hL heL hJ heJ

theorem both4096 (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Executed [] d) :
    FastMixed ∧ RowsWithin 4096 Eval.head.get Slope.local12 1100000006000017 :=
  prefix4096 h97 hL heL hJ heJ

#print axioms no_tails
#print axioms recover
#print axioms extend
#print axioms both_by
#print axioms prefix2048
#print axioms prefix4096
#print axioms both2048
#print axioms both4096
end Winding.SlopeProducts.Deadline.Translated
