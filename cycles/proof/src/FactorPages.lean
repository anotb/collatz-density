import FactorIntervals

/-!
# Checked contiguous pages of interval products

A page proves the endpoint triple, as well as every intermediate floor.
An append requires the very same endpoint as its right-hand start.
-/
namespace Winding.SlopeProducts.Cert

def phase (u v : Box) (n : ℕ) : ℕ := (u.r+v.r*n)%R

def read (u v : Box) : ℕ → ℕ
  | 0 => digit u
  | i+1 => read (advance u v) v i

def testPage (u v w : Box) : ℕ → Bool
  | 0 => u.r == w.r && u.lo == w.lo && u.hi == w.hi
  | i+1 => narrow u && testPage (advance u v) v w i

structure Segment (u v w : Box) (n : ℕ) where
  get : ℕ → ℕ
  ok : Valid u → Valid v → Valid w ∧ w.r = phase u v n ∧
    ∀ i < n, Entry R (phase u v i) (get i)

variable {u v w z : Box} {n m : ℕ}

private theorem phase_step (u v : Box) (i : ℕ) :
    phase (advance u v) v i = phase u v (i+1) := by
  dsimp only [phase,advance]
  rw [Nat.mod_add_mod]
  congr 1
  ring

theorem page_sound (h : testPage u v w n = true) (hu : Valid u) (hv : Valid v) :
    Valid w ∧ w.r = phase u v n ∧ ∀ i < n, Entry R (phase u v i) (read u v i) := by
  induction n generalizing u with
  | zero =>
    simp only [testPage,Bool.and_eq_true,beq_iff_eq] at h
    have hw : u = w := by
      cases u
      cases w
      simp only [Box.mk.injEq]
      exact ⟨h.1.1,h.1.2,h.2⟩
    subst w
    exact ⟨hu,by simp [phase,Nat.mod_eq_of_lt hu.1],fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rw [testPage,Bool.and_eq_true] at h
    obtain ⟨he,hr,hg⟩ := ih h.2 (advance_valid hu hv)
    refine ⟨he,hr.trans (phase_step u v n),?_⟩
    intro i hi
    cases i with
    | zero =>
      have hz : phase u v 0 = u.r := by simp [phase,Nat.mod_eq_of_lt hu.1]
      rw [hz,read]
      exact entry_of_narrow hu h.1
    | succ i =>
      rw [read,← phase_step]
      exact hg _ (by omega)

def page (u v w : Box) (n : ℕ) (h : testPage u v w n = true) : Segment u v w n :=
  ⟨read u v,page_sound h⟩

private theorem phase_add (he : w.r = phase u v n) (i : ℕ) :
    phase w v i = phase u v (n+i) := by
  unfold phase at he ⊢
  rw [he,Nat.mod_add_mod,mul_add,Nat.add_assoc]

def append (a : Segment u v w n) (b : Segment w v z m) : Segment u v z (n+m) where
  get i := if i < n then a.get i else b.get (i-n)
  ok hu hv := by
    obtain ⟨hw,he,ha⟩ := a.ok hu hv
    obtain ⟨hz,hf,hb⟩ := b.ok hw hv
    refine ⟨hz,hf.trans (phase_add he m),?_⟩
    intro i hi
    split
    · exact ha i (by assumption)
    have h := hb (i-n) (by omega)
    rw [phase_add he,Nat.add_sub_of_le (by omega)] at h
    exact h

theorem append_entry (a : Segment u v w n) (b : Segment w v z m)
    (hu : Valid u) (hv : Valid v) :
    ∀ i < n+m, Entry R (phase u v i) ((append a b).get i) :=
  ((append a b).ok hu hv).2.2

#print axioms page_sound
#print axioms append_entry
end Winding.SlopeProducts.Cert
