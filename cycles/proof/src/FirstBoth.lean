import FirstProduct
import FactorTable

/-!
# The six initial assignments and the two-table implications

The only initial-grid input is clearance at all integer cells admitted
by each specified profile. The concrete four-factor mantissas and
contiguity of the six intervals are proved here.
-/
namespace Winding.SlopeProducts.Cert.InitialGrid
open Shift History History.OpenPath Slope.Bounded Comb CombLate

def assignments : List Piece :=
  [⟨0,70368744177664,.classic 20,5⟩,
   ⟨70368744177664,95107755802624,.classic 20,5⟩,
   ⟨95107755802624,211106232532992,.history,10⟩,
   ⟨211106232532992,211140592271360,.history,10⟩,
   ⟨211140592271360,212205744160768,.history,10⟩,
   ⟨212205744160768,431166034846567,.history,10⟩]

theorem adjacent97 : Pieces.Adjacent 0 assignments Q := by
  norm_num [assignments,Pieces.Adjacent,Q]

theorem profiles97 : ∀ d ∈ assignments,
    d.stop ≤ Q ∧ d.kind.allowed false ∧ 2 ≤ d.blocks ∧ d.blocks ≤ 10 := by
  norm_num [assignments,Profile.allowed,Q]

def Returned97 : Prop :=
  ∀ d ∈ assignments, ∀ r, d.first ≤ r → r < d.stop → ∀ b, 47 ≤ b → b < 97 →
    let m := sample (upper97 r) b
    d.kind.test Eval.head.get Slope.local12 m d.blocks → Cleared m

theorem mixed97 (hr : Returned97) : Mixed 97 Q Eval.head.get := by
  apply join97 (T := Slope.local12) (Pieces.prefix_cover adjacent97 le_rfl)
  intro d hd
  obtain ⟨hstop,hp,hl,hu⟩ := profiles97 d hd
  refine ⟨hp,hl,hu,?_⟩
  intro r hlo hhi
  obtain ⟨hf,hm⟩ := row97 (hhi.trans_le hstop)
  exact ⟨upper97 r,hf,hm,hr d hd r hlo hhi⟩

variable {z n N : ℕ} {L : List Job} {cut : Cuts} {age : Ages} {F : Costs}

theorem first_bound (hs : SmallDescent 48) (h₀ : Returned97)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    Ordinary.Bounds z n 1114548031663007 (2^98) 431166034846567 683381996816440 ∧
    (Ordinary.oddVisits z n = 431166034846567 ∧ n = 1114548031663007 ∨
      483615324366283 ≤ Ordinary.oddVisits z n) :=
  Eval.certified97 hz hn he hne hs (mixed97 h₀)

theorem both (hs : SmallDescent 48) (h₀ : Returned97)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d) :
    Data Eval.head.get Slope.local12 N :=
  finite_data hs (mixed97 h₀) h hr

theorem peak_both (hs : SmallDescent 48) (h₀ : Returned97)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^112 < ordinary^[t] z :=
  peak112 hs (mixed97 h₀) h hr hN ha hc hf hw hz hn he hne

theorem window_both (hs : SmallDescent 48) (h₀ : Returned97)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hc : Marked age cut) (hf : ValidCosts F) (hw : Wrapped cut F)
    (hz : 0 < z) (hn : Nonsettling z) (s : ℕ) (hp : 0 < s) :
    ∃ t, s ≤ Ordinary.oddVisits z t ∧ Ordinary.oddVisits z t < s+7254229865596261 ∧
      ordinary^[t] z % 2 = 1 ∧ 2^112 < ordinary^[t+1] z :=
  window112 hs (mixed97 h₀) h hr hN ha hc hf hw hz hn s hp

theorem length_both (hs : SmallDescent 48) (h₀ : Returned97)
    (h : Pieces.Adjacent 0 (L.map Job.piece) N) (hr : ∀ d ∈ L, Job.returned d)
    (hN : 550000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n) (he : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 914781359212850 ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, 1032894234233834536877092828827 < ordinary^[t] z :=
  length_threshold hs (mixed97 h₀) h hr hN hz hn he hne

#print axioms adjacent97
#print axioms profiles97
#print axioms mixed97
#print axioms first_bound
#print axioms both
#print axioms peak_both
#print axioms window_both
#print axioms length_both
end Winding.SlopeProducts.Cert.InitialGrid
