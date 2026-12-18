import SlopeLocalGrid
import BoundedProfiles
import BoundedRate
import ShortWindow

/-!
# Integer clearance on adjacent pieces of the moving grid

Each external test uses the concrete integer product, with the offset 64.
Only the floor data and integer clearance are supplied for a moving piece.
The mantissa enclosure and passage to each finite contact theorem are proved.
-/
namespace Winding.SlopeProducts.Pieces
open Shift History History.OpenPath Slope.Bounded Comb CombLate

/-- Half-open pieces in index order. Handles any number of devices or cuts. -/
def Adjacent : ℕ → List Piece → ℕ → Prop
  | a, [], b => a = b
  | a, d :: rest, b =>
      a = d.first ∧ d.first ≤ d.stop ∧ Adjacent d.stop rest b

/-- Check on the original integer of each accepted cell, at the physical product. -/
def ReturnedPiece (T : ℕ → ℕ) (d : Piece) : Prop :=
  d.stop ≤ Slope.count ∧ d.kind.allowed true ∧ 2 ≤ d.blocks ∧ d.blocks ≤ 10 ∧
  ∀ t, d.first ≤ t → t < d.stop →
    ∀ b, 47 ≤ b → b < 101 →
      let m := sample (upper T t) b
      d.kind.test Eval.head.get Slope.local12 m d.blocks → Cleared m

variable {T : ℕ → ℕ} {a b N z n : ℕ} {d : Piece} {L J : List Piece}

theorem covered (h : Adjacent a L b) {t : ℕ} (ha : a ≤ t) (hb : t < b) :
    ∃ p ∈ L, p.first ≤ t ∧ t < p.stop := by
  induction L generalizing a with
  | nil =>
    change a = b at h
    omega
  | cons p rest ih =>
    obtain ⟨rfl,_,hr⟩ := h
    by_cases hp : t < p.stop
    · exact ⟨p,List.mem_cons_self,ha,hp⟩
    obtain ⟨e,he,hl,hu⟩ := ih hr (by omega)
    exact ⟨e,List.mem_cons_of_mem _ he,hl,hu⟩

theorem prefix_cover (h : Adjacent 0 L b) (hn : N ≤ b) : Cover N L :=
  fun _ ht => covered h (Nat.zero_le _) (lt_of_lt_of_le ht hn)

theorem extend_chain (h : Adjacent a L b) (ht : Adjacent b J N) :
    Adjacent a (L ++ J) N := by
  induction L generalizing a with
  | nil =>
    change a = b at h
    subst a
    exact ht
  | cons p rest ih =>
    obtain ⟨rfl,hl,hr⟩ := h
    exact ⟨rfl,hl,ih hr⟩

theorem piece_checked (ht : Factors T) (hr : ReturnedPiece T d) :
    d.checked Eval.head.get Slope.local12 true Slope.denom.toNat 101 Slope.row := by
  obtain ⟨hs,hp,hl,hu,hc⟩ := hr
  refine ⟨hp,hl,hu,?_⟩
  intro t hlo hhi
  have hm := row_mantissa ht (lt_of_lt_of_le hhi hs)
  exact ⟨upper T t,hm.1,hm.2,hc t hlo hhi⟩

theorem product_rows (ht : Factors T) (h : Cover N L)
    (hr : ∀ d ∈ L, ReturnedPiece T d) :
    Rows Eval.head.get Slope.local12 N :=
  join101 h (fun d hd => piece_checked ht (hr d hd))

theorem product_data (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (h : Adjacent 0 L N) (hr : ∀ d ∈ L, ReturnedPiece T d) :
    Data Eval.head.get Slope.local12 N :=
  certified hs hm (product_rows ht (prefix_cover h le_rfl) hr)

/-- The 97-bit hypothesis may itself be checked as a separate list of pieces. -/
theorem both_grids (hs : SmallDescent 48) (hj : Adjacent 0 J Q)
    (hj' : ∀ d ∈ J, d.checked Eval.head.get Slope.local12 false Q 97 id)
    (ht : Factors T) (h : Adjacent 0 L N) (hr : ∀ d ∈ L, ReturnedPiece T d) :
    Data Eval.head.get Slope.local12 N :=
  product_data hs (join97 (prefix_cover hj le_rfl) hj') ht h hr

/-- Both devices use the same price predicate when the profile is local12. -/
def prices (a b : ℕ) : Piece := ⟨a,b,.prices,10⟩

theorem price_receipt (hb : b ≤ Slope.count) (hr : ∀ t, a ≤ t → t < b →
    ∀ s, 47 ≤ s → s < 101 →
      let m := sample (upper T t) s
      Slope.LocalPass Eval.head.get Slope.local12 m 10 → Cleared m) :
    ReturnedPiece T (prices a b) :=
  ⟨hb,rfl,(by decide : 2 ≤ 10),le_rfl,hr⟩

/-- The initial two assignments leave the middle interval open. Both halves
of that middle interval must be checked at the chosen split. -/
def firstPieces (split : ℕ) : List Piece :=
  [prices 0 77515569758208, prices 77515569758208 split,
   prices split 140737488355328, prices 140737488355328 483615333368467]

theorem first_adjacent {split : ℕ} (hl : 77515569758208 ≤ split)
    (hu : split ≤ 140737488355328) :
    Adjacent 0 (firstPieces split) 483615333368467 :=
  ⟨rfl,by decide,rfl,hl,rfl,hu,rfl,by decide,rfl⟩

variable {cut : Cuts} {age : Ages} {F : Costs}

/-- The prefix suffices for the cycle peak, conditional on the late checks. -/
theorem peak112 (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (h : Adjacent 0 L N) (hr : ∀ d ∈ L, ReturnedPiece T d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^112 < ordinary^[t] z :=
  wrapped_peak (product_data hs hm ht h hr) hN ha hc hf hw hz hn he hne

/-- The same prefix and late checks imply a peak in every long odd-rank window. -/
theorem window112 (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (h : Adjacent 0 L N) (hr : ∀ d ∈ L, ReturnedPiece T d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : Nonsettling z) (s : ℕ) (hp : 0 < s) :
    ∃ t, s ≤ Ordinary.oddVisits z t ∧ Ordinary.oddVisits z t < s+7254229865596261 ∧
      ordinary^[t] z % 2 = 1 ∧ 2^112 < ordinary^[t+1] z :=
  wrapped_window_fast (product_data hs hm ht h hr) hN ha hc hf hw hz hn s hp

/-- The length result has a longer prefix and needs no late checks. -/
theorem length_threshold (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (h : Adjacent 0 L N) (hr : ∀ d ∈ L, ReturnedPiece T d)
    (hN : 550000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, 1032894234233834536877092828827 < ordinary^[t] z :=
  ordinary_bounds (product_data hs hm ht h hr) hN hz hn he hne

/-- The complete scheduled grid discharges the row count by arithmetic. -/
theorem full_length (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ht : Factors T) (h : Adjacent 0 L 550000006000017) (hr : ∀ d ∈ L, ReturnedPiece T d)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, 1032894234233834536877092828827 < ordinary^[t] z :=
  length_threshold hs hm ht h hr (by decide) hz hn he hne

#print axioms covered
#print axioms prefix_cover
#print axioms extend_chain
#print axioms piece_checked
#print axioms product_rows
#print axioms product_data
#print axioms both_grids
#print axioms price_receipt
#print axioms first_adjacent
#print axioms peak112
#print axioms window112
#print axioms length_threshold
#print axioms full_length
end Winding.SlopeProducts.Pieces
