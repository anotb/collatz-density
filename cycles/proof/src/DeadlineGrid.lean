import DeadlineSteps
import FirstBoth
import FiniteReturn

/-!
# The six 97-bit intervals at the actual return deadline

Every profile uses the 64-block return test. The conventional intervals
retry by exact direct steps and the history intervals use eight 32-bit
limbs. In either case the retry starts at the original decoded integer.
-/
namespace Winding.SlopeProducts.Deadline
open Shift History History.OpenPath History.OpenPath.FiniteWindow
open Slope.Bounded Cert.InitialGrid

def Retry (p : Profile) (x : ℕ) : Prop :=
  match p with
  | .classic _ => Direct 2048 x
  | .history => Wide 2048 x
  | .prices => False

/-- Exact external return obligation. No cell is postponed for a later replay. -/
def Executed97 : Prop :=
  ∀ d ∈ assignments, ∀ r, d.first ≤ r → r < d.stop → ∀ b, 47 ≤ b → b < 97 →
    let m := sample (upper97 r) b
    d.kind.test Eval.head.get Slope.local12 m d.blocks →
      Primary 64 (decode m) ∨ Retry d.kind (decode m)

/-- Same cells, recording only the deadline for an actual descent. -/
def ByTime (T : ℕ) : Prop :=
  ∀ d ∈ assignments, ∀ r, d.first ≤ r → r < d.stop → ∀ b, 47 ≤ b → b < 97 →
    let m := sample (upper97 r) b
    d.kind.test Eval.head.get Slope.local12 m d.blocks → Clears T m

theorem old_time : ByTime 100000 ↔ Returned97 := Iff.rfl

theorem closed2048 (h : Executed97) : ByTime 2048 := by
  intro d hd r hl hu b hb hb' m hp
  apply deadline
  rcases h d hd r hl hu b hb hb' hp with hfast | hslow
  · exact Or.inl hfast
  right
  change Retry d.kind (decode m) at hslow
  cases hk : d.kind with
  | classic _ => rw [hk] at hslow; exact hslow
  | history => rw [hk] at hslow; exact (wide_iff _ _).mp hslow
  | prices => rw [hk] at hslow; exact False.elim hslow

variable {T U w z d : ℕ}

theorem weaken (h : ByTime T) (hle : T ≤ U) : ByTime U := by
  intro p hp r hl hu b hb hb' m pass
  obtain ⟨t,ht,he⟩ := h p hp r hl hu b hb hb' pass
  exact ⟨t,ht.trans hle,he⟩

/-- Use the literal four-column mantissa and the exact six intervals. -/
theorem mixed_by (h : ByTime T) : MixedWithin T 97 Q Eval.head.get := by
  intro r hr
  obtain ⟨p,hp,hl,hu⟩ := Pieces.prefix_cover adjacent97 le_rfl r hr
  obtain ⟨_,ha,hn,hn'⟩ := profiles97 p hp
  obtain ⟨hf,hm⟩ := row97 hr
  refine ⟨upper97 r,hf,hm,?_⟩
  intro b hb hb'
  have hc := h p hp r hl hu b hb hb'
  cases he : p.kind with
  | classic L =>
    rw [he] at ha hc
    exact Or.inl ⟨L,p.blocks,ha.1,ha.2,hn,hn',hc⟩
  | history =>
    rw [he] at hc
    exact Or.inr ⟨p.blocks,hn,hn',hc⟩
  | prices =>
    rw [he] at ha
    exact False.elim (Bool.false_ne_true ha)

theorem mixed2048 (h : Executed97) : MixedWithin 2048 97 Q Eval.head.get :=
  mixed_by (closed2048 h)

theorem fast_from_deadline (h : ByTime 2048) : FastMixed :=
  mixed_by (weaken h (by decide : 2048 ≤ 4096))

theorem fast_mixed (h : Executed97) : FastMixed :=
  fast_from_deadline (closed2048 h)

theorem original (h : Executed97) : Returned97 :=
  old_time.mp (weaken (closed2048 h) (by decide))

theorem optimal2048 (h : Executed97) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ 2048, 2^58 ≤ shortcut^[i] w)
    (ho : Optimal (hgt Q) P Q 16 w z d) :
    ∃ j : ℕ, 1 ≤ j ∧ d+j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  recross_by_history (by decide : 120 ≤ 2048) Eval.head_valid (mixed2048 h) hw hf ho

/-- This finite return uses only the given interval of the path. -/
theorem recross2048 (h : Executed97) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ 2048, 2^58 ≤ shortcut^[i] w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 120 ∧
      B (shortcut^[j] w) ≤ B w + P * oddCount w j - (Q : ℤ) * j :=
  recross (by decide : 120 ≤ 2048) Eval.head_valid (mixed2048 h) hw hf

#print axioms old_time
#print axioms closed2048
#print axioms weaken
#print axioms mixed_by
#print axioms mixed2048
#print axioms fast_from_deadline
#print axioms fast_mixed
#print axioms original
#print axioms optimal2048
#print axioms recross2048
end Winding.SlopeProducts.Deadline
