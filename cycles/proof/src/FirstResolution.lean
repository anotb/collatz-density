import WindowSmall
import FirstPocket

/-!
# Agreement of coefficient time and stopping time to a finite horizon

The two externally supplied inputs have different roles. A pre-existing
list of first-drop records is used below 2^61. The 97 grid gives a
local comparison above 2^61.
-/
namespace Winding.History.OpenPath.First
open Shift

variable {x t : ℕ}

def CoefficientAt (x t : ℕ) : Prop :=
  3 ^ oddCount x t < (2 : ℕ)^t ∧ ∀ i < t, ¬ 3 ^ oddCount x i < (2 : ℕ)^i

def DropAt (x t : ℕ) : Prop :=
  shortcut^[t] x < x ∧ ∀ i < t, x ≤ shortcut^[i] x

theorem all_small (record : RecordRange) : Agreement (2^61-1) := by
  intro y hy u hf
  by_cases h : y < 2^19
  · exact FirstPocket.pocket hf.1 h hf.2.1 hf.2.2.1 hf.2.2.2
  exact small_window record (by omega) (by omega) hf

theorem all_short (scan : FiniteWindow.FastMixed) (record : RecordRange)
    (hf : Failure x t) : Alternatives x t := by
  apply above_short scan _ hf
  by_contra! h
  exact all_small record x (by omega) t hf

theorem drop_cross (h : shortcut^[t] x < x) :
    3 ^ oddCount x t < (2 : ℕ)^t := by
  have h₀ := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℕ)^t)
  rw [affine] at h₀
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right x hh
  omega

/-- An agreement assertion on the existence of a previous drop gives
equality of the *first* dates in each direction. -/
theorem first_iff (hx : 1 < x)
    (ok : ∀ i ≤ t, ¬Failure x i) : CoefficientAt x t ↔ DropAt x t := by
  constructor
  · rintro ⟨hc,hp⟩
    have hs : ∀ i < t, x ≤ shortcut^[i] x := fun i hi =>
      le_of_not_gt fun h => hp i hi (drop_cross h)
    have ht : 0 < t := by
      by_contra! hh
      rw [show t=0 by omega,oddCount_zero] at hc
      norm_num at hc
    refine ⟨lt_of_not_ge fun h => ok t le_rfl ⟨hx,ht,hc,?_⟩,hs⟩
    intro i hi
    rcases hi.eq_or_lt with e|e
    · exact e ▸ h
    · exact hs i e
  · rintro ⟨hd,hp⟩
    refine ⟨drop_cross hd,?_⟩
    intro i hi hc
    have hn : 0 < i := by
      by_contra! hh
      rw [show i=0 by omega,oddCount_zero] at hc
      norm_num at hc
    exact ok i hi.le ⟨hx,hn,hc,fun j hj => hp j (hj.trans_lt hi)⟩

/-- First time formulation with the conventional 97-grid deadline. -/
theorem standard_equivalence (scan : Mixed 97 Q Eval.head.get)
    (small : Agreement 28000000000000000000) (hx : 1 < x) (ht : t < 600251839738223) :
    CoefficientAt x t ↔ DropAt x t := by
  refine first_iff hx fun i hi hf => ?_
  exact (hi.trans_lt ht).not_ge (first_bound (all_inputs scan small hf)).2

/-- First time formulation directly with the shorter scan and record table. -/
theorem record_equivalence (scan : FiniteWindow.FastMixed) (record : RecordRange)
    (hx : 1 < x) (ht : t < 600251839738223) :
    CoefficientAt x t ↔ DropAt x t := by
  refine first_iff hx fun i hi hf => ?_
  exact (hi.trans_lt ht).not_ge (first_bound (all_short scan record hf)).2

#print axioms all_small
#print axioms all_short
#print axioms drop_cross
#print axioms first_iff
#print axioms standard_equivalence
#print axioms record_equivalence
end Winding.History.OpenPath.First
