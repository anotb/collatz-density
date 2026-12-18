import DeadlineGrid
import ShortRows

/-!
# Conditional clearance by a common deadline for both grids

A successful fast test or secondary walk costs at most 2,048 shortcuts
from the original integer. A residual must match a checked original input.
The common deadline is the larger of 2,048 and all residual walk lengths.
-/
namespace Winding.SlopeProducts.Deadline.Tilt
open Shift History History.OpenPath History.OpenPath.FiniteWindow
open Cert Continuation Slope.Short

structure Tail where
  start : ℕ
  steps : ℕ

def TailsValid (ts : List Tail) : Prop :=
  ∀ t ∈ ts, shortcut^[t.steps] t.start < 2^48

def budget : List Tail → ℕ
  | [] => 2048
  | t :: rest => max t.steps (budget rest)

def Secondary (e : Transport) (x : ℕ) : Prop :=
  match e with
  | .preview => Direct 2048 x
  | .tile _ => Wide 2048 x

def Done (ts : List Tail) (e : Transport) (x : ℕ) : Prop :=
  Primary 64 x ∨ Secondary e x ∨ ∃ t ∈ ts, t.start = x

/-- A complete interval of the local-price scan. -/
def Executed (ts : List Tail) (job : Job) : Prop :=
  job.hi ≤ Slope.count ∧
  ∀ z, job.lo ≤ z → z < job.hi → ∀ d < 54,
    accepted (job.via z) (upper table z) d →
      Done ts (job.via z) (source (upper table z) d).x

variable {ts : List Tail} {e : Transport} {N D M x : ℕ} {L : List Job} {job : Job}

theorem bound (ts : List Tail) :
    2048 ≤ budget ts ∧ ∀ t ∈ ts, t.steps ≤ budget ts := by
  induction ts with
  | nil => exact ⟨le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons t rest ih =>
    rw [budget]
    refine ⟨ih.1.trans (le_max_right _ _),?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with he | h
    · rw [he]
      exact le_max_left _ _
    exact (ih.2 _ h).trans (le_max_right _ _)

theorem no_tails (e : Transport) (x : ℕ) :
    Done [] e x ↔ Primary 64 x ∨ Secondary e x := by
  simp [Done]

theorem within (hv : TailsValid ts) (h : Done ts e x) :
    ∃ j ≤ budget ts, shortcut^[j] x < 2^48 := by
  obtain ⟨hb,ht⟩ := bound ts
  rcases h with h | h | ⟨t,hm,rfl⟩
  · obtain ⟨j,hj,he⟩ := primary_sound h
    exact ⟨j,by omega,he⟩
  · have hd : Direct 2048 x := by
      cases e with
      | preview => exact h
      | tile lane => exact (wide_iff _ _).mp h
    obtain ⟨j,hj,he⟩ := direct_sound hd
    exact ⟨j,hj.trans hb,he⟩
  exact ⟨t.steps,ht t hm,hv t hm⟩

theorem recover (hv : TailsValid ts) (hb : budget ts ≤ 100000) (h : Executed ts job) :
    job.returned := by
  refine ⟨h.1,?_⟩
  intro z hl hu d hd ha
  obtain ⟨j,hj,he⟩ := within hv (h.2 z hl hu d hd ha)
  exact ⟨j,hj.trans hb,he⟩

/-- The concrete mantissa and the ten-block local predicate supply every cell. -/
theorem rows (hv : TailsValid ts)
    (ha : Pieces.Adjacent 0 (L.map Job.piece) N) (he : ∀ q ∈ L, Executed ts q) :
    RowsWithin (budget ts) Eval.head.get Slope.local12 N := by
  intro z hz
  obtain ⟨p,hp,hl,hu⟩ := Pieces.prefix_cover ha le_rfl z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have h := he q hq
  change q.lo ≤ z at hl
  change z < q.hi at hu
  obtain ⟨hf,hm⟩ := concrete_row (hu.trans_le h.1)
  refine ⟨upper table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have test := (accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := within hv (h.2 z hl hu (100-b) (by omega) test)
  rw [source_eq hb hb'] at hc
  exact ⟨j,hj,hc⟩

theorem rows_by (hv : TailsValid ts) (hd : budget ts ≤ D)
    (ha : Pieces.Adjacent 0 (L.map Job.piece) N) (he : ∀ q ∈ L, Executed ts q)
    (hm : M ≤ N) : RowsWithin D Eval.head.get Slope.local12 M :=
  (rows hv ha he).weaken hd hm

theorem rows2048 (ha : Pieces.Adjacent 0 (L.map Job.piece) N)
    (he : ∀ q ∈ L, Executed [] q) :
    RowsWithin 2048 Eval.head.get Slope.local12 N :=
  rows (by simp [TailsValid]) ha he

theorem both (h₀ : Executed97) (hv : TailsValid ts) (hd : budget ts ≤ D)
    (ha : Pieces.Adjacent 0 (L.map Job.piece) N) (he : ∀ q ∈ L, Executed ts q) :
    MixedWithin D 97 Q Eval.head.get ∧ RowsWithin D Eval.head.get Slope.local12 N :=
  ⟨mixed_by (Deadline.weaken (closed2048 h₀) ((bound ts).1.trans hd)),
   rows_by hv hd ha he le_rfl⟩

theorem both2048 (h₀ : Executed97) (ha : Pieces.Adjacent 0 (L.map Job.piece) N)
    (he : ∀ q ∈ L, Executed [] q) :
    MixedWithin 2048 97 Q Eval.head.get ∧ RowsWithin 2048 Eval.head.get Slope.local12 N :=
  ⟨mixed2048 h₀,rows2048 ha he⟩

#print axioms bound
#print axioms no_tails
#print axioms within
#print axioms recover
#print axioms rows
#print axioms rows_by
#print axioms rows2048
#print axioms both
#print axioms both2048
end Winding.SlopeProducts.Deadline.Tilt
