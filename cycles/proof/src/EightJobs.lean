import EightTables
import EightFront
import EightRate

/-!
# From actual accepted starts to the mixed-grid rate

The rows of the fifth prefix and the four new tables need not be executed
by the same workers. The inclusive low bit is 63 only in the new tests.
-/
namespace Winding.SlopeProducts.Deadline.Eighth
open Shift History History.OpenPath Slope.Bounded
open Slope.Bounded.Eight (Rows8 oldEnd)
open Mix (Block)

def Executed5 (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ Slope.count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
    Continuation.accepted (job.via z) (upper MixFifth.table z) d →
      Tilt.Done ts (job.via z) (Continuation.source (upper MixFifth.table z) d).x

def Executed8 (b : Block) (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ Mix.count b ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
    MixAdmission.accepted (job.via z) (upper (Mix.table b) z) d →
      Tilt.Done ts (job.via z) (MixAdmission.source (upper (Mix.table b) z) d).x

variable {N z n : ℕ} {b : Block} {ts : List Tilt.Tail} {job : Cert.Job}
  {J L K V U : List Cert.Job} {jobs : Block → List Cert.Job}

/-- Replace the original front by either of the accelerator lookups. -/
def Quick (limit : ℕ → ℕ) (b : Block) (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ Mix.count b ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
    MixFront.quick limit (job.via z) (upper (Mix.table b) z) d →
      Tilt.Done ts (job.via z) (MixAdmission.source (upper (Mix.table b) z) d).x

theorem quick_iff {limit : ℕ → ℕ} (hl : MixFront.ValidLookup limit) :
    Quick limit b ts job ↔ Executed8 b ts job := by
  unfold Quick Executed8
  refine and_congr_right fun hhi => ?_
  refine forall_congr' fun z => forall_congr' fun _ => forall_congr' fun hz =>
    forall_congr' fun d => forall_congr' fun hd => ?_
  obtain ⟨hf,_⟩ := Mix.row_mantissa8 b (hz.trans_le hhi)
  have he := MixFront.quick_iff (b := 103-d) hl (job.via z) hf (by omega) (by omega)
  rw [show 103-(103-d)=d by omega] at he
  rw [he]

theorem no_tails8 (b : Block) (job : Cert.Job) :
    Executed8 b [] job ↔
      job.hi ≤ Mix.count b ∧
      ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 41,
        MixAdmission.accepted (job.via z) (upper (Mix.table b) z) d →
          let x := (MixAdmission.source (upper (Mix.table b) z) d).x
          Primary 64 x ∨ Tilt.Secondary (job.via z) x := by
  simp only [Executed8,Tilt.no_tails]

theorem recover8 (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (he : Executed8 b ts job) :
    MixAdmission.Returns (Mix.table b) job.via job.lo job.hi := by
  intro z hl hu d hd' ha
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (he.2 z hl hu d hd' ha)
  exact ⟨j,hj.trans hd,hc⟩

theorem rows8 {tails : Block → List Tilt.Tail}
    (hv : ∀ b, Tilt.TailsValid (tails b)) (hd : ∀ b, Tilt.budget (tails b) ≤ 100000)
    (ha : ∀ b, Pieces.Adjacent 0 ((jobs b).map Cert.Job.piece) (Mix.count b))
    (he : ∀ b q, q ∈ jobs b → Executed8 b (tails b) q) :
    Rows8 Eval.head.get Slope.local12 := by
  intro t hl hu
  obtain ⟨b,z,hz,rfl⟩ := Mix.locate hl hu
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered (ha b) (Nat.zero_le z) hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hf,hm⟩ := Mix.row_mantissa8 b hz
  refine ⟨upper (Mix.table b) z,hf,hm,?_⟩
  exact fun _ hb hb' => MixAdmission.local_cell
    (recover8 (hv b) (hd b) (he b q hq)) hlo hhi hf hb hb'

theorem rows5 (h₀ : Rows Eval.head.get Slope.local12 2200000005500016)
    (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (ha : Pieces.Adjacent 5500016 (U.map Cert.Job.piece) N)
    (he : ∀ q ∈ U, Executed5 ts q)
    (hN : oldEnd ≤ MixFifth.shift + N) :
    Rows Eval.head.get Slope.local12 oldEnd := by
  intro t ht
  by_cases hold : t < 2200000005500016
  · exact h₀ t hold
  let z := t - MixFifth.shift
  have hs : 2200000005500016 = MixFifth.shift + 5500016 := by decide
  have hz : z + MixFifth.shift = t := by unfold z; omega
  have hl : 5500016 ≤ z := by omega
  have hu : z < N := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha hl hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hlim,hret⟩ := he q hq
  obtain ⟨hf,hm⟩ := MixFifth.concrete_row (hhi.trans_le hlim)
  rw [hz] at hm
  refine ⟨upper MixFifth.table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have test := (Continuation.accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (hret z hlo hhi (100-b) (by omega) test)
  rw [Continuation.source_eq hb hb'] at hc
  exact ⟨j,hj.trans hd,hc⟩


theorem cycles {tails : Block → List Tilt.Tail}
    (h₀ : Data Eval.head.get Slope.local12 2200000005500016)
    (hv5 : Tilt.TailsValid ts) (hd5 : Tilt.budget ts ≤ 100000)
    (ha5 : Pieces.Adjacent 5500016 (U.map Cert.Job.piece) N)
    (he5 : ∀ q ∈ U, Executed5 ts q)
    (hN : oldEnd ≤ MixFifth.shift + N)
    (hv : ∀ b, Tilt.TailsValid (tails b)) (hd : ∀ b, Tilt.budget (tails b) ≤ 100000)
    (ha : ∀ b, Pieces.Adjacent 0 ((jobs b).map Cert.Job.piece) (Mix.count b))
    (he : ∀ b q, q ∈ jobs b → Executed8 b (tails b) q)
    (small : Slope.Bounded.Eight.ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  have h5 := rows5 h₀.rows hv5 hd5 ha5 he5 hN
  have h : Data Eval.head.get Slope.local12 oldEnd := ⟨h₀.floor,h₀.front,h₀.old,h₀.plane,h5⟩
  exact Slope.Bounded.Eight.ordinary8 h le_rfl (rows8 hv hd ha he) small hz hn hr hne

def blockId : Block → ℕ
  | .part0 => 0
  | .part1 => 1
  | .part2 => 2
  | .part3 => 3

def parts : Block → ℕ
  | .part3 => 116
  | _ => 500

def boundary (b : Block) (p : ℕ) := min (Mix.count b) (2^40*p)
abbrev Mode := ℕ → ℕ → Continuation.Transport
def make (m : Mode) (b : Block) (p : ℕ) : Cert.Job :=
  ⟨boundary b p, boundary b (p+1), m (500*blockId b+p)⟩
def schedule (m : Mode) (b : Block) (n : ℕ) := (List.range n).map (make m b)
def lane (z : ℕ) : Fin 128 := ⟨z%128,Nat.mod_lt _ (by decide)⟩
def tile : Mode := fun _ z => .tile (lane z)
def preview : Mode := fun _ _ => .preview

theorem tile_lane (p s a k : ℕ) (v : Fin 128) :
    lane (2^40*p + 2^34*s + 2^23*a + 128*k + v.val) = v := by
  apply Fin.ext
  dsimp only [lane]
  omega

theorem job_shape (m : Mode) (b : Block) {p : ℕ} (hp : p < parts b) :
    let i := 500*blockId b+p
    i < 1616 ∧ i/500 = blockId b ∧ i%500 = p ∧
    (make m b p).lo = 2^40*p ∧
    (make m b p).hi = min (Mix.count b) ((make m b p).lo + 2^40) ∧
    (make m b p).hi - (make m b p).lo = if i = 1615 then 458788139722 else 2^40 := by
  cases b <;> dsimp only [make,boundary,parts,Mix.count,blockId] at * <;>
    split <;> omega

theorem adjacent (m : Mode) (b : Block) (n : ℕ) :
    Pieces.Adjacent 0 ((schedule m b n).map Cert.Job.piece) (boundary b n) := by
  induction n with
  | zero =>
    change 0 = boundary b 0
    simp [boundary]
  | succ n ih =>
    rw [schedule,List.range_succ,List.map_append,List.map_append]
    refine Pieces.extend_chain ih ?_
    change boundary b n = boundary b n ∧ boundary b n ≤ boundary b (n+1) ∧
      boundary b (n+1) = boundary b (n+1)
    unfold boundary
    omega

theorem complete (m : Mode) (b : Block) :
    Pieces.Adjacent 0 ((schedule m b (parts b)).map Cert.Job.piece) (Mix.count b) := by
  have h := adjacent m b (parts b)
  rw [show boundary b (parts b) = Mix.count b by cases b <;> decide] at h
  exact h

theorem fifth_prefix :
    MixFifth.shift + Fourth.boundary 294 < oldEnd ∧
    oldEnd ≤ MixFifth.shift + Fourth.boundary 295 := by decide

set_option maxRecDepth 4096 in
/-- An arbitrary choice of transport per job and row. The first 295 pieces of the
fifth grid suffice, followed by 1,616 pieces with a 41-choice input mask. -/
theorem with_descent (m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he5 : ∀ p < 295, Executed5 [] (Fourth.job p))
    (he : ∀ b p, p < parts b → Executed8 b [] (make m b p))
    (floor48 : SmallDescent 48) (small : Slope.Bounded.Eight.ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  have hr₀ := (Quadrupled.all4096 h97 hL heL hJ heJ hK heK hV heV).2
  have h₀ := Quadrupled.cycle_data h97 hr₀ floor48
  refine cycles (U := Fourth.schedule 295) (N := Fourth.boundary 295) (ts := [])
    (tails := fun _ => []) (jobs := fun b => schedule m b (parts b)) h₀
    (by simp [Tilt.TailsValid]) (by decide) (Fourth.adjacent 295) ?_ fifth_prefix.2
    (fun _ => by simp [Tilt.TailsValid]) (fun _ => by decide) (complete m) ?_
    small hz hn hr hne
  · intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact he5 p (List.mem_range.mp hp)
  intro b q h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact he b p (List.mem_range.mp hp)

/-- First-drop agreement may supply the small-input condition. -/
theorem scheduled (m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he5 : ∀ p < 295, Executed5 [] (Fourth.job p))
    (he : ∀ b p, p < parts b → Executed8 b [] (make m b p))
    (floor48 : SmallDescent 48) (small : First.Agreement (2^64-1))
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  exact with_descent m h97 hL heL hJ heJ hK heK hV heV he5 he floor48
    (Slope.Bounded.Eight.of_agreement small) hz hn hr hne

/-- Alternatively, one ordinary descent certificate below 2^64 supplies both
small-input assumptions. It need only cover odd inputs greater than one. -/
theorem scheduled64 (m : Mode) (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Quadrupled.Executed [] d)
    (he5 : ∀ p < 295, Executed5 [] (Fourth.job p))
    (he : ∀ b p, p < parts b → Executed8 b [] (make m b p))
    (small : SmallDescent 64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  obtain ⟨floor48,cond⟩ := Slope.Bounded.Eight.of_descent small
  exact with_descent m h97 hL heL hJ heJ hK heK hV heV he5 he floor48 cond hz hn hr hne

#print axioms quick_iff
#print axioms no_tails8
#print axioms recover8
#print axioms rows8
#print axioms rows5
#print axioms cycles
#print axioms tile_lane
#print axioms job_shape
#print axioms adjacent
#print axioms complete
#print axioms fifth_prefix
#print axioms with_descent
#print axioms scheduled
#print axioms scheduled64
end Winding.SlopeProducts.Deadline.Eighth
