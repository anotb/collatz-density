import LateScan

/-!
# Wrapped j=1 clearance for the 112-bit cycle search

The source inverse mask is tested only below depth six. The trit
omission is applied to each fresh word, including the pending odd
state at the right endpoint. Direct rows use length zero here and
have only a possible subsequent screen.
-/
namespace Winding.CombLate
open Comb Comb.Address History History.OpenPath Shift
open Slope.Bounded (Data)

def tritMod (d : ℕ) : ℕ := if d < 6 then 3^13 else 3

theorem low_code (u h X L j : ℕ) (hj : j ≤ L) :
    rightCode u h X j = rightCode u h (X%2^L) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h₀ : oddCount X j = oddCount (X%2^L) j :=
      Nat.pow_right_injective (by decide : 1 < 3) (residue X L j (by omega)).1
    have h₁ : oddCount X (j+1) = oddCount (X%2^L) (j+1) :=
      Nat.pow_right_injective (by decide : 1 < 3) (residue X L (j+1) hj).1
    rw [oddCount_succ,oddCount_succ,h₀] at h₁
    rw [rightCode,rightCode,ih (by omega),h₀,Nat.add_left_cancel h₁]

theorem RightLive.residue {cut : Cuts} {u h X L : ℕ} (hr : RightLive cut u h X L) :
    RightLive cut u h (X%2^L) L := by
  intro j hj hj'
  have h₀ : oddCount X j = oddCount (X%2^L) j :=
    Nat.pow_right_injective (by decide : 1 < 3) (Shift.residue X L j hj').1
  dsimp only
  rw [← h₀,← low_code _ _ _ _ _ hj']
  exact hr j hj hj'

def Segment (cut : Cuts) (F : Costs) (t d m h L W A C P R lo hi M I J U : ℕ) : Prop :=
  let Y := first P I C lo
  let b₀ := addr R J Y
  let E := width P hi Y
  advance P lo (residueY P I C) ≤ min (P-1) (hi-lo) →
    ∀ shift ≤ b₀+E, R ∣ shift →
      ∀ b < R, start b₀ shift 0 ≤ b → b < finish b₀ E shift R →
        let y := rebuild P R Y b₀ shift b
        let r := trit M U (source P M A C Y) shift b₀
        b%3 ≠ (3-r%3)%3 →
        (d < 6 → Gate F 112 t d 12 (2^(A+1)*(r+b))) →
        RightLive cut (t+m) h ((2*y+1)%2^L) L →
        Screen (t+m) h ((2*y+1)%2^W) W → Clear 112 (2*y+1)

def Wrapped (cut : Cuts) (F : Costs) : Prop :=
  ∀ t < T, ∀ d < 63, Crossing 112 t d →
    ∃ m ≤ 36, Plan t d m ∧
    ∀ h < 63, ∃ L ≤ 45, ∃ W ≤ 237, Probe t m L W ∧
      let A := halvings m t d h
      let lo := bottom₁ 112 (t+m) h
      let hi := top₁ 112 (t+m) h
      let P := 3^m
      let M := tritMod d
      let R := 2^(L-1)
      ∀ C ≤ 2^A*(2*hi+1), LeftLive cut t m t d 0 h A C →
        ∃ I ≤ P, ∃ J ≤ R, ∃ U ≤ M,
          P*R ≤ lo ∧ 2^(A+1)*I ≡ 1 [MOD P] ∧
          P*J ≡ 1 [MOD R] ∧ 2^(A+1)*U ≡ 1 [MOD M] ∧
          Segment cut F t d m h L W A C P R lo hi M I J U

variable {cut : Cuts} {age : Ages} {F : Costs} {G H : Table} {z n N : ℕ}

theorem Wrapped.coverage (hw : Wrapped cut F) : Coverage cut F := by
  intro t ht d hd ht'
  obtain ⟨m,hm,hp,depths⟩ := hw t ht d hd ht'
  refine ⟨m,hm,hp,?_⟩
  intro h hh
  obtain ⟨L,hL,W,hW,hp',cases'⟩ := depths h hh
  refine ⟨L,hL,W,hW,hp',?_⟩
  intro y hhi hlo
  dsimp only
  intro C hc word w _ he hu hg hr hs
  have hc' : C ≤ 2^(halvings m t d h)*(2*top₁ 112 (t+m) h+1) :=
    hc.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨I,_,J,_,U,_,hlow,hI,hJ,hU,test⟩ := cases' C hc' word
  have hp : (3^m : ℕ)%2 = 1 := by rw [Nat.pow_mod]; simp
  have hm : 0 < tritMod d := by unfold tritMod; split <;> decide
  have hm' : 3 ∣ tritMod d := by unfold tritMod; split <;> decide
  obtain ⟨hv,s,hs',hs'',hb,hrec,stripe,j,_,hy,hwrap⟩ :=
    locate hp (by positivity) hlow hI hJ hlo hhi he
  obtain ⟨ha,ha'⟩ := stripe 0 _ (Nat.zero_le _) hb
  have htr := trit_source (by positivity) hm hU hy he hwrap
  have hbad := bad_class hm' hU htr
  have htest := test hv s hs' hs'' _ hb ha ha'
  dsimp only at htest
  rw [hrec] at htest
  refine htest (fun h => hu (hbad.mpr h)) ?_ hr.residue hs
  intro hd'
  have hg' := hg hd'
  unfold Gate at hg' ⊢
  unfold Nat.ModEq at htr
  rw [show tritMod d = 3^(12+1) by rw [tritMod,ite_eq_left hd']] at htr ⊢
  rwa [← htr]

/-- All bounded scan and table hypotheses remain visible. -/
theorem wrapped_peak (h : Data G H N) (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hm : Marked age cut)
    (hf : ValidCosts F) (hc : Wrapped cut F)
    (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^112 < ordinary^[t] z :=
  late_peak h hN (ha.safe hm) hf hc.coverage hz hn hr hne

#print axioms low_code
#print axioms RightLive.residue
#print axioms Wrapped.coverage
#print axioms wrapped_peak
end Winding.CombLate
