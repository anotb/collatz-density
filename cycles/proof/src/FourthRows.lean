import FourthFactors
import ThirdRows

/-!
# The translated mantissa at the physical row

The table uses local indices z. The row it encloses has original index
z + 1650000000000000. The third grid stops at local index 550000005500016,
so the fourth job list must start at local index 5500016. The integer descent checks stay explicit.
-/
namespace Winding.SlopeProducts.Fourth
open Shift History History.OpenPath Slope.Bounded

/-- The signed offset of sixteen is already included in B₀. -/
theorem physical_row (z : ℕ) : Slope.row (z + shift) = (A*z+B₃)%R := by
  rw [signed_row,phase_shift,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc,Nat.add_comm (A*shift)]

theorem digits (z : ℕ) :
    (low (z%W) + (mid (z/W%W) + high (z/(W*W))))%R = Slope.row (z + shift) := by
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [physical_row,low,mid,high]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  congr 1
  conv_rhs => rw [hz]
  ring

/-- Normalization needs a positive final residue throughout the fourth grid. -/
theorem nonzero {z : ℕ} (hz : z < Slope.count) : 0 < Slope.row (z + shift) := by
  rw [physical_row]
  by_contra! hn
  have h0 : (A*z+B₃)%R = 0 := by omega
  have hm : 550000000000000 ∣ R := ⟨431166034846567,by decide⟩
  have h₁ : (A*z+B₃)%550000000000000 = 0 := by rw [← Nat.mod_mod_of_dvd _ hm,h0,Nat.zero_mod]
  have h₂ : (A*z+B₃+z)%550000000000000 = 5500016 := by
    have he : A*z+B₃+z = B₃ + 550000000000000*(683381996816440*z) := by
      unfold A
      ring
    rw [he,Nat.add_mul_mod_self_left]
    decide
  have h₃ : z%550000000000000 = 5500016 := by
    rw [Nat.add_mod,h₁,zero_add,Nat.mod_mod] at h₂
    exact h₂
  have hcases : z = 5500016 ∨ z = 550000005500016 := by
    unfold Slope.count at hz
    omega
  rcases hcases with rfl | rfl <;> norm_num [A,B₃,R] at h0

theorem concrete_row {z : ℕ} (hz : z < Slope.count) :
    upper table z < 2^128 ∧
    Mantissa Slope.denom.toNat (Slope.row (z + shift)) (upper table z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    unfold Slope.count at hz
    unfold W
    omega
  have hr := nonzero hz
  rw [← digits] at hr
  have hu := normalized (by decide : R ≤ 2^100)
    (show low (z%W) < R from Nat.mod_lt _ (by decide))
    (show mid (z/W%W) < R from Nat.mod_lt _ (by decide))
    (show high (z/(W*W)) < R from Nat.mod_lt _ (by decide))
    hr (factors.1 _ hi) (factors.2.1 _ hj) (factors.2.2 _ hk)
  rw [← denom_eq,← digits]
  exact hu.2.2

/-- Bounds and transport are local to the translated device. -/
def returned (d : Cert.Job) : Prop :=
  d.hi ≤ Slope.count ∧ Continuation.Returns table d.via d.lo d.hi

variable {J : List Cert.Job} {N : ℕ}

/-- Mix transports by row. The translated grid starts at the exact end
of the third grid in physical coordinates. -/
theorem extended_rows (h₀ : Rows Eval.head.get Slope.local12 1650000005500016)
    (ha : Pieces.Adjacent 5500016 (J.map Cert.Job.piece) N)
    (he : ∀ q ∈ J, returned q) :
    Rows Eval.head.get Slope.local12 (shift + N) := by
  intro t ht
  by_cases hold : t < 1650000005500016
  · exact h₀ t hold
  let z := t - shift
  have hs : 1650000005500016 = shift + 5500016 := by decide
  have hz : z + shift = t := by unfold z; omega
  have hl : 5500016 ≤ z := by omega
  have hu : z < N := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha hl hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hlim,hret⟩ := he q hq
  obtain ⟨hf,hm⟩ := concrete_row (hhi.trans_le hlim)
  rw [hz] at hm
  refine ⟨upper table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have hp := (Continuation.accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := hret z hlo hhi (100-b) (by omega) hp
  rw [Continuation.source_eq hb hb'] at hc
  exact ⟨j,hj,hc⟩

/-- A successful fourth suffix excludes the first pair left by the tripled test. -/
theorem period (h₀ : Data Eval.head.get Slope.local12 1650000005500016)
    (ha : Pieces.Adjacent 5500016 (J.map Cert.Job.piece) 550000005500016)
    (he : ∀ q ∈ J, returned q)
    {z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    (Ordinary.oddVisits z n = 2365627332311699 ∧ n = 6115057944706767) ∨
    (2849242656677982 ≤ Ordinary.oddVisits z n ∧
      4515942766289725 ≤ n - Ordinary.oddVisits z n ∧ 7365185422967707 ≤ n) := by
  have h := certified h₀.floor h₀.old (extended_rows h₀.rows ha he)
  have hp := DoubleRate.ordinary_pair (j := 4) h (by decide) (by decide) (by decide) hz hn hr hne
  norm_num [DoubleRate.den,DoubleRate.num,P,Q,q0,p0] at hp
  omega

/-- Tiling from this nonaligned origin uses the local offset inside the job. -/
def lane (z : ℕ) : Fin 128 := ⟨(z - 5500016) % 128, Nat.mod_lt _ (by decide)⟩

theorem tile_lane (p s b k : ℕ) (v : Fin 128) :
    lane (5500016 + 2^40*p + 2^34*s + 2^23*b + 128*k + v.val) = v := by
  apply Fin.ext
  dsimp only [lane]
  omega

/-- Full pieces have 2^40 rows. The last piece ends at the exact physical
stop after translation. The job list is in row order, independently of
the order in which the pieces were assigned or executed. -/
def boundary (p : ℕ) := min 550000005500016 (5500016 + 2^40*p)
def job (p : ℕ) : Cert.Job :=
  ⟨boundary p, boundary (p+1), fun z => .tile (lane z)⟩
def schedule (n : ℕ) := (List.range n).map job

theorem job_shape (p : ℕ) (hp : p < 501) :
    (job p).lo = 5500016 + 2^40*p ∧
    (job p).hi = min 550000005500016 ((job p).lo + 2^40) ∧
    (job p).hi - (job p).lo = if p = 500 then 244186112000 else 2^40 := by
  dsimp only [job,boundary]
  split <;> omega

theorem adjacent (n : ℕ) :
    Pieces.Adjacent 5500016 ((schedule n).map Cert.Job.piece) (boundary n) := by
  induction n with
  | zero => exact (show 5500016 = boundary 0 by decide)
  | succ n ih =>
    rw [schedule,List.range_succ,List.map_append,List.map_append]
    refine Pieces.extend_chain ih ?_
    change boundary n = boundary n ∧ boundary n ≤ boundary (n+1) ∧ boundary (n+1) = boundary (n+1)
    unfold boundary
    omega

set_option maxRecDepth 4096 in
theorem full_schedule :
    Pieces.Adjacent 5500016 ((schedule 501).map Cert.Job.piece) 550000005500016 := by
  have h := adjacent 501
  rw [show boundary 501 = 550000005500016 by decide] at h
  exact h

theorem joined :
    Third.shift + 550000005500016 = shift + 5500016 ∧
    shift + 5500016 = 1650000005500016 ∧
    shift + boundary 501 = 2200000005500016 ∧
    boundary 501 - boundary 0 = 550000000000000 := by decide

#print axioms job_shape
#print axioms adjacent
#print axioms full_schedule
#print axioms joined
#print axioms physical_row
#print axioms digits
#print axioms nonzero
#print axioms concrete_row
#print axioms extended_rows
#print axioms period
#print axioms tile_lane
end Winding.SlopeProducts.Fourth

namespace Winding.SlopeProducts.Deadline.Quadrupled
open Shift History History.OpenPath History.OpenPath.FiniteWindow
open Continuation Slope.Short

/-- A translated local-price interval, with optional original-input tails. -/
def Executed (ts : List Tilt.Tail) (job : Cert.Job) : Prop :=
  job.hi ≤ Slope.count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
    accepted (job.via z) (upper Fourth.table z) d →
      Tilt.Done ts (job.via z) (source (upper Fourth.table z) d).x

variable {ts us : List Tilt.Tail} {L J K V : List Cert.Job} {D N : ℕ} {job : Cert.Job}

/-- Without residuals, each accepted original input must pass one of the two tests. -/
theorem no_tails (job : Cert.Job) :
    Executed [] job ↔
      job.hi ≤ Slope.count ∧
      ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
        accepted (job.via z) (upper Fourth.table z) d →
          let x := (source (upper Fourth.table z) d).x
          Primary 64 x ∨ Tilt.Secondary (job.via z) x := by
  simp only [Executed,Tilt.no_tails]

theorem recover (hv : Tilt.TailsValid ts) (hd : Tilt.budget ts ≤ 100000)
    (he : Executed ts job) : Fourth.returned job := by
  refine ⟨he.1,?_⟩
  intro z hl hu d hd' ha
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (he.2 z hl hu d hd' ha)
  exact ⟨j,hj.trans hd,hc⟩

/-- The first three grids supply all overlapping rows. The translated jobs supply
the rest, with a separate upper bound on any residual walk. -/
theorem extend (h₀ : RowsWithin D Eval.head.get Slope.local12 1650000005500016)
    (hv : Tilt.TailsValid us) (hd : Tilt.budget us ≤ D)
    (ha : Pieces.Adjacent 5500016 (J.map Cert.Job.piece) N)
    (he : ∀ q ∈ J, Executed us q) :
    RowsWithin D Eval.head.get Slope.local12 (Fourth.shift + N) := by
  intro t ht
  by_cases hold : t < 1650000005500016
  · exact h₀ t hold
  let z := t - Fourth.shift
  have hs : 1650000005500016 = Fourth.shift + 5500016 := by decide
  have hz : z + Fourth.shift = t := by unfold z; omega
  have hl : 5500016 ≤ z := by omega
  have hu : z < N := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha hl hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hlim,hret⟩ := he q hq
  obtain ⟨hf,hm⟩ := Fourth.concrete_row (hhi.trans_le hlim)
  rw [hz] at hm
  refine ⟨upper Fourth.table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have test := (accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := Tilt.within hv (hret z hlo hhi (100-b) (by omega) test)
  rw [source_eq hb hb'] at hc
  exact ⟨j,hj.trans hd,hc⟩

theorem all4096 (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Executed [] d) :
    FastMixed ∧ RowsWithin 4096 Eval.head.get Slope.local12 2200000005500016 := by
  obtain ⟨hm,hr⟩ := Tripled.all4096 h97 hL heL hJ heJ hK heK
  exact ⟨hm,extend hr (us := []) (by simp [Tilt.TailsValid]) (by decide) hV heV⟩

set_option maxRecDepth 4096 in
/-- The 501 physical intervals with a common residual budget, if needed. -/
theorem scheduled (h₀ : RowsWithin D Eval.head.get Slope.local12 1650000005500016)
    (hv : Tilt.TailsValid us) (hd : Tilt.budget us ≤ D)
    (he : ∀ p < 501, Executed us (Fourth.job p)) :
    RowsWithin D Eval.head.get Slope.local12 2200000005500016 := by
  refine extend (J := Fourth.schedule 501) (N := 550000005500016) h₀ hv hd Fourth.full_schedule ?_
  intro d h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact he p (List.mem_range.mp hp)

#print axioms scheduled
#print axioms no_tails
#print axioms recover
#print axioms extend
#print axioms all4096
end Winding.SlopeProducts.Deadline.Quadrupled
