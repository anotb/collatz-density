import LeadSwitch
import LeadTable
import EightJobs

/-! A leading mixed table can replace the first 295 old fifth-grid jobs. -/
namespace Winding.SlopeProducts.Deadline.Eighth.Left
open Shift History History.OpenPath Slope.Bounded
open Slope.Bounded.Eight (RowsFrom Rows8 ordinary_from)
open Mix (Block)
open Mix.Lead (origin count table)

def Executed (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
    MixAdmission.accepted (job.via z) (upper table z) d →
      Tilt.Done ts (job.via z) (MixAdmission.source (upper table z) d).x

variable {N z n : ℕ} {ts : List Tilt.Tail} {job : Cert.Job}
  {J L K V U : List Cert.Job} {jobs : Block → List Cert.Job}

def Quick (limit : ℕ → ℕ) (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
    MixFront.quick limit (job.via z) (upper table z) d →
      Tilt.Done ts (job.via z) (MixAdmission.source (upper table z) d).x

theorem quick_iff {limit : ℕ → ℕ} (hl : MixFront.ValidLookup limit) :
    Quick limit ts job ↔ Executed ts job := by
  unfold Quick Executed
  refine and_congr_right fun hhi => ?_
  refine forall_congr' fun z => forall_congr' fun _ => forall_congr' fun hz =>
    forall_congr' fun d => forall_congr' fun hd => ?_
  obtain ⟨hf,_⟩ := Mix.Lead.row (hz.trans_le hhi)
  have he := MixFront.quick_iff (b := 103-d) hl (job.via z) hf (by omega) (by omega)
  rw [show 103-(103-d)=d by omega] at he
  rw [he]

theorem no_tails (job : Cert.Job) :
    Executed [] job ↔
      job.hi ≤ count ∧
      ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
        MixAdmission.accepted (job.via z) (upper table z) d →
          let x := (MixAdmission.source (upper table z) d).x
          Primary 64 x ∨ Tilt.Secondary (job.via z) x := by
  simp only [Executed,Tilt.no_tails]

theorem recover (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (he : Executed ts job) :
    MixAdmission.Returns table job.via job.lo job.hi := by
  intro z hl hu d hd' ha
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (he.2 z hl hu d hd' ha)
  exact ⟨j,hj.trans hd,hc⟩

theorem joined {cursor : ℕ} (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (ha : Pieces.Adjacent cursor (U.map Cert.Job.piece) count)
    (he : ∀ q ∈ U, Executed ts q)
    (hs : Rows8 Eval.head.get Slope.local12) :
    RowsFrom (origin+cursor) Eval.head.get Slope.local12 := by
  intro t hl hu
  by_cases hl' : Slope.Bounded.Eight.first ≤ t
  · exact hs t hl' hu
  let z := t - origin
  have hh : origin+count=Slope.Bounded.Eight.first := Mix.Lead.endpoints.2.2.2.1
  have hz : z < count := by unfold z; omega
  have heq : z + origin = t := by unfold z; omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha (show cursor ≤ z by unfold z; omega) hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hf,hm⟩ := Mix.Lead.row hz
  rw [heq] at hm
  refine ⟨upper table z,hf,hm,?_⟩
  exact fun _ hb hb' => MixAdmission.local_cell (recover hv hd (he q hq)) hlo hhi hf hb hb'

def boundary (p : ℕ) := min count (2^40*p)
def make (m : Mode) (p : ℕ) : Cert.Job :=
  ⟨boundary p,boundary (p+1),m p⟩
def schedule (m : Mode) (n : ℕ) := (List.range n).map (make m)

theorem job_shape (m : Mode) {p : ℕ} (hp : p < 295) :
    (make m p).lo = 2^40*p ∧
    (make m p).hi = min count ((make m p).lo + 2^40) ∧
    (make m p).hi - (make m p).lo = if p = 294 then 662138712605 else 2^40 := by
  dsimp only [make,boundary,count]
  split <;> omega

theorem adjacent (m : Mode) (n : ℕ) :
    Pieces.Adjacent 0 ((schedule m n).map Cert.Job.piece) (boundary n) := by
  induction n with
  | zero => exact (show 0 = boundary 0 by decide)
  | succ n ih =>
    rw [schedule,List.range_succ,List.map_append,List.map_append]
    refine Pieces.extend_chain ih ?_
    change boundary n = boundary n ∧ boundary n ≤ boundary (n+1) ∧
      boundary (n+1) = boundary (n+1)
    unfold boundary
    omega

theorem complete (m : Mode) :
    Pieces.Adjacent 0 ((schedule m 295).map Cert.Job.piece) count := by
  have h := adjacent m 295
  rw [show boundary 295 = count by decide] at h
  exact h

/-- At each full piece boundary an old prefix and a leading mixed suffix
overlap in precisely sixteen physical indices. -/
theorem alignment {p : ℕ} (hp : p < 295) :
    MixFifth.shift + Fourth.boundary p = origin + boundary p + 16 ∧
    boundary p ≤ count := by
  unfold MixFifth.shift Fourth.boundary origin boundary count
  omega

theorem cycles {cursor : ℕ} {tails : Block → List Tilt.Tail}
    (h₀ : Data Eval.head.get Slope.local12 (2200000005500016+cursor))
    (hcut : cursor ≤ count)
    (hv0 : Tilt.TailsValid ts) (hd0 : Tilt.budget ts ≤ 100000)
    (ha0 : Pieces.Adjacent cursor (U.map Cert.Job.piece) count)
    (he0 : ∀ q ∈ U, Executed ts q)
    (hv : ∀ b, Tilt.TailsValid (tails b)) (hd : ∀ b, Tilt.budget (tails b) ≤ 100000)
    (ha : ∀ b, Pieces.Adjacent 0 ((jobs b).map Cert.Job.piece) (Mix.count b))
    (he : ∀ b q, q ∈ jobs b → Executed8 b (tails b) q)
    (small : Slope.Bounded.Eight.ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  have hg := joined hv0 hd0 ha0 he0 (rows8 hv hd ha he)
  have hN : origin+cursor+16 ≤ 2200000005500016+cursor := by unfold origin; omega
  have hL : 0 < origin+cursor ∧ origin+cursor+120 ≤ Slope.Bounded.Eight.seam := by
    unfold count at hcut
    unfold origin Slope.Bounded.Eight.seam
    omega
  exact ordinary_from h₀ hN hL hg small hz hn hr hne

set_option maxRecDepth 4096 in
/-- The lead and suffix can use separate transports. The first four moving grids
provide all required old-slope results. -/
theorem with_descent (m₀ m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he0 : ∀ p < 295, Executed [] (make m₀ p))
    (he : ∀ b p, p < parts b → Executed8 b [] (Eighth.make m b p))
    (floor48 : SmallDescent 48) (small : Slope.Bounded.Eight.ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  have hr₀ := (Quadrupled.all4096 h97 hL heL hJ heJ hK heK hV heV).2
  have h₀ := Quadrupled.cycle_data h97 hr₀ floor48
  refine cycles (cursor := 0) (U := schedule m₀ 295) (ts := [])
    (tails := fun _ => []) (jobs := fun b => Eighth.schedule m b (parts b)) h₀ (by decide)
    (by simp [Tilt.TailsValid]) (by decide) (complete m₀) ?_
    (fun _ => by simp [Tilt.TailsValid]) (fun _ => by decide) (Eighth.complete m) ?_
    small hz hn hr hne
  · intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact he0 p (List.mem_range.mp hp)
  intro b q h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact he b p (List.mem_range.mp hp)

/-- First-drop agreement may supply the small-input condition. -/
theorem scheduled (m₀ m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he0 : ∀ p < 295, Executed [] (make m₀ p))
    (he : ∀ b p, p < parts b → Executed8 b [] (Eighth.make m b p))
    (floor48 : SmallDescent 48) (small : First.Agreement (2^64-1))
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  exact with_descent m₀ m h97 hL heL hJ heJ hK heK hV heV he0 he floor48
    (Slope.Bounded.Eight.of_agreement small) hz hn hr hne

/-- Alternatively, one ordinary descent certificate below 2^64 supplies both
small-input assumptions. It need only cover odd inputs greater than one. -/
theorem scheduled64 (m₀ m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he0 : ∀ p < 295, Executed [] (make m₀ p))
    (he : ∀ b p, p < parts b → Executed8 b [] (Eighth.make m b p))
    (small : SmallDescent 64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  obtain ⟨floor48,cond⟩ := Slope.Bounded.Eight.of_descent small
  exact with_descent m₀ m h97 hL heL hJ heJ hK heK hV heV he0 he floor48 cond hz hn hr hne

#print axioms quick_iff
#print axioms no_tails
#print axioms recover
#print axioms joined
#print axioms job_shape
#print axioms adjacent
#print axioms complete
#print axioms alignment
#print axioms cycles
#print axioms with_descent
#print axioms scheduled
#print axioms scheduled64
end Winding.SlopeProducts.Deadline.Eighth.Left

