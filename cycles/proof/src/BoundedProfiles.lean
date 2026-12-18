import BoundedContact
import LocalPlane

/-! A union of half-open intervals. A device may change profiles between intervals.
The row mantissa can depend on both the interval and the index. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift

inductive Profile where
  | classic (depth : ℕ)
  | history
  | prices

def Profile.allowed (tilt : Bool) : Profile → Prop
  | .classic L => 12 ≤ L ∧ L ≤ 24
  | .history => True
  | .prices => tilt = true

def Profile.test (F T : Table) (m n : ℕ) : Profile → Prop
  | .classic L => Pass m L n
  | .history => HistoryPass F m 16 n
  | .prices => LocalPass F T m n

structure Piece where
  first : ℕ
  stop : ℕ
  kind : Profile
  blocks : ℕ

def Piece.checked (F T : Table) (tilt : Bool) (q B : ℕ) (index : ℕ → ℕ)
    (d : Piece) : Prop :=
  Profile.allowed tilt d.kind ∧ 2 ≤ d.blocks ∧ d.blocks ≤ 10 ∧
  ∀ t, d.first ≤ t → t < d.stop → ∃ u < 2^128, Mantissa q (index t) u ∧
    ∀ b, 47 ≤ b → b < B →
      Profile.test F T (sample u b) d.blocks d.kind → Cleared (sample u b)

/-- Intervals can overlap. No interval may stand in for an uncovered index. -/
def Cover (N : ℕ) (A : List Piece) : Prop :=
  ∀ t < N, ∃ d ∈ A, d.first ≤ t ∧ t < d.stop

variable {A C : List Piece} {F T : Table} {N : ℕ}

theorem join97 (hc : Cover Q A)
    (hd : ∀ d ∈ A, Piece.checked F T false Q 97 id d) :
    Mixed 97 Q F := by
  intro t ht
  obtain ⟨d,hd',hl,hu⟩ := hc t ht
  obtain ⟨hp,hn,hn',hh⟩ := hd d hd'
  obtain ⟨u,hu',hm,ha⟩ := hh t hl hu
  refine ⟨u,hu',hm,?_⟩
  intro b hb hb'
  have h := ha b hb hb'
  cases he : d.kind with
  | classic L =>
    rw [he] at hp h
    exact Or.inl ⟨L,d.blocks,hp.1,hp.2,hn,hn',h⟩
  | history =>
    rw [he] at h
    exact Or.inr ⟨d.blocks,hn,hn',h⟩
  | prices =>
    rw [he] at hp
    exact False.elim (Bool.false_ne_true hp)

theorem join101 (hc : Cover N C)
    (hd : ∀ d ∈ C, Piece.checked F T true denom.toNat 101 row d) :
    Rows F T N := by
  intro t ht
  obtain ⟨d,hd',hl,hu⟩ := hc t ht
  obtain ⟨hp,hn,hn',hh⟩ := hd d hd'
  obtain ⟨u,hu',hm,ha⟩ := hh t hl hu
  refine ⟨u,hu',hm,?_⟩
  intro b hb hb'
  have h := ha b hb hb'
  cases he : d.kind with
  | classic L =>
    rw [he] at hp h
    exact Or.inl ⟨L,d.blocks,hp.1,hp.2,hn,hn',h⟩
  | history =>
    rw [he] at h
    exact Or.inr (Or.inl ⟨d.blocks,hn,hn',h⟩)
  | prices =>
    rw [he] at h
    exact Or.inr (Or.inr ⟨d.blocks,hn,hn',h⟩)

theorem certified (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hg : Rows Eval.head.get local12 N) : Data Eval.head.get local12 N :=
  ⟨hs,Eval.head_valid,hm,local12_valid,hg⟩

theorem combine (hs : SmallDescent 48)
    (hA : Cover Q A)
    (ha : ∀ d ∈ A, Piece.checked Eval.head.get local12 false Q 97 id d)
    (hC : Cover N C)
    (hc : ∀ d ∈ C, Piece.checked Eval.head.get local12 true denom.toNat 101 row d) :
    Data Eval.head.get local12 N :=
  certified hs (join97 hA ha) (join101 hC hc)

theorem from_full (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hg : LocalMixed Eval.head.get local12) : Data Eval.head.get local12 count :=
  certified hs hm hg

#print axioms join97
#print axioms join101
#print axioms certified
#print axioms combine
#print axioms from_full
end Winding.Slope.Bounded
