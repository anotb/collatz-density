import LateBridge

/-!
# Local age certificates and the 112-bit finite scan

To certify an age at most seven it is enough to exhibit one contributing
edge. The forward pass need not find every permissible omission.
-/
namespace Winding.CombLate
open Comb History History.OpenPath Shift
open Slope.Bounded (Data)

abbrev Ages := ℕ → ℕ → ℕ → ℕ → ℕ

/-- An entry after the cumulative minimum can use the same predecessor
as any smaller endpoint depth, with a correspondingly larger last gap. -/
def LocalAges (age : Ages) : Prop :=
  ∀ o < 804, ∀ j < 50, ∀ e < (o+j+1)/32, ∀ Y < N3,
    age o (o+j+1) e Y ≤ 7 →
      0 < j ∧ ∃ d < 32, ∃ X < N3, c (o+j)+d < c (o+j+1)+e ∧ next (o+j) d X = Y ∧
        ((Target (o+j) d ∧ X%3 ≠ 0 ∧ age o (o+j+1) e Y = 1) ∨
         (d < (o+j)/32 ∧ age o (o+j+1) e Y = age o (o+j) d X + 1))

def Marked (age : Ages) (cut : Cuts) : Prop :=
  ∀ o < 804, ∀ j, 1 ≤ j → j ≤ 50 → ∀ Y < N3,
    cut o (o+j) Y < (o+j)/32 → age o (o+j) (cut o (o+j) Y) Y ≤ 7

variable {age : Ages} {cut : Cuts} {o e Y j B t d w n N s₀ s m : ℕ}
    {z : ℕ → State} {x a D : ℕ → ℕ} {F : Costs} {G H : Table}

theorem LocalAges.tagged (ha : LocalAges age) (ho : o < 804) (hj : 1 ≤ j) (hh : j ≤ 50)
    (he : e < (o+j)/32) (hy : Y < N3) (h : age o (o+j) e Y ≤ 7) :
    ∃ t, o < t ∧ 1 ≤ age o (o+j) e Y ∧ t+age o (o+j) e Y = o+j ∧
      Tagged t (age o (o+j) e Y) e Y := by
  induction j generalizing e Y with
  | zero => omega
  | succ j ih =>
    rw [← Nat.add_assoc] at he h ⊢
    obtain ⟨hj',d,_,X,hX,hc,hn,hr⟩ := ha o ho j (by omega) e he Y hy h
    have ht : Advance (o+j) d X Y := by rw [← hn]; exact next_advance _ _ _
    rcases hr with ⟨hw,hu,heq⟩ | ⟨hd,heq⟩
    · rw [heq]
      exact ⟨o+j,by omega,le_rfl,rfl,Tagged.grow (.seed hw hu) he hc ht⟩
    · obtain ⟨t,h₁,h₂,h₃,h₄⟩ := ih hj' (by omega) hd hX (by omega)
      rw [heq]
      refine ⟨t,h₁,by omega,by omega,Tagged.grow h₄ ?_ ?_ ?_⟩ <;> rwa [h₃]

theorem LocalAges.safe (ha : LocalAges age) (hm : Marked age cut) : Safe cut := by
  intro o ho j hj hh Y hy he
  have h := hm o ho j hj hh Y hy he
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := ha.tagged ho hj hh he hy h
  exact ⟨t,_,h₁,h₂,h,h₃,h₄⟩

theorem JBox.base_le (hv : JBox B t d w) (ho : w%2 = 1) : base B t d ≤ w := by
  have hd : 0 < divisor := by unfold divisor Q; positivity
  have hs : 0 < scale t d := by unfold scale; positivity
  have ht := hv.1
  change numer B t * (divisor+693146487412) / (2*scale t d*divisor) ≤ w/2 at ht
  have hn := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*scale t d*divisor)).mp
    (Nat.lt_succ_of_le ht)
  have hh : numer B t * divisor < (w+1) * scale t d * divisor := by
    calc
      _ ≤ numer B t * (divisor+693146487412) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := hn.trans_eq (by rw [Nat.succ_eq_add_one,show w+1 = 2*(w/2+1) by omega]; ring)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_mul_lt_mul_right hh))


theorem Witness.mask (h : Witness x D s₀ s z) (r : Original x a D)
    (hf : ValidCosts F) (hd : (z s).d < 6) : Gate F 112 s (z s).d 12 (z s).x := by
  have ht := (h.row r).2.2.2.1
  have he : s=s₀ := by
    rcases h.first.eq_or_lt with e|e
    · exact e.symm
    · exact (hd.not_ge (h.changed e).2.1).elim
  have hs := h.stop.le
  rw [h.original he _ le_rfl hs]
  have hb := (r.box s hs).base_le (r.odd s hs)
  have hp := Prior.cost hf (r.prior hs (by omega : 12 ≤ s)) (r.odd s hs) (by decide)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hb _)).trans hp

/-- No phase, ceiling, or history test at a nonoriginal source. A
replacement must already have rejoined at the chosen midpoint. -/
def Plan (s d m : ℕ) : Prop :=
  s+m ≤ T ∧ ((24 ≤ d ∧ m = 0) ∨ (d < 24 ∧ 7 ≤ m ∧ s+m < 804))

def Probe (s m L W : ℕ) : Prop :=
  s+m+W ≤ T ∧ ((m = 0 ∧ L = 0 ∧ (W = 0 ∨ W = 193)) ∨
    (0 < m ∧ 1 ≤ L ∧ W = L+192))

/-- For a direct row the left equation reduces to w=2*y+1 and there
is no trit cutoff on the right. At any other row L is the right word
length, W the total forward screen length. -/
def Coverage (cut : Cuts) (F : Costs) : Prop :=
  ∀ t < T, ∀ d < 63, Crossing 112 t d →
    ∃ m ≤ 36, Plan t d m ∧
    ∀ h < 63, ∃ L ≤ 45, ∃ W ≤ 237, Probe t m L W ∧
      ∀ y ≤ top₁ 112 (t+m) h, bottom₁ 112 (t+m) h ≤ y →
        let X := 2*y+1
        let A := halvings m t d h
        ∀ C ≤ 2^A*X, LeftLive cut t m t d 0 h A C →
          ∀ w ≤ 2^A*X, 2^A*X = 3^m*w+C → w%3 ≠ 0 →
            (d < 6 → Gate F 112 t d 12 w) →
            RightLive cut (t+m) h X L →
            Screen (t+m) h (X % 2^W) W → Clear 112 X

theorem Unpruned.word (hn : Unpruned s z) (hc : Chain z s T) (hs : Safe cut)
    (hp : Plan s (z s).d m) (hm : m ≤ 36) :
    let A := halvings m s (z s).d (z (s+m)).d
    ∃ C ≤ 2^A*(z (s+m)).x, LeftLive cut s m s (z s).d 0 (z (s+m)).d A C ∧
      2^A*(z (s+m)).x = 3^m*(z s).x+C := by
  rcases hp with ⟨ht,⟨_,rfl⟩|⟨_,_,hb⟩⟩
  · simp [halvings,LeftLive]
  · obtain ⟨A,C,hw,ha,he⟩ := hn.left hc hs (by omega : s < 804) le_rfl
      (by omega : s+m ≤ s+50) ht
    dsimp only
    rw [show halvings m s (z s).d (z (s+m)).d = A by unfold halvings; omega]
    rw [show image z s s = 0 by simp [image,code]] at hw
    exact ⟨C,by omega,hw,he⟩

/-- The selected row forces clearance at a true cycle state, a contradiction. -/
theorem excluded (r : Original x a D) (hs : Safe cut) (hf : ValidCosts F)
    (h : Coverage cut F) : False := by
  obtain ⟨s₀,s,z,hz,hn⟩ := latest r
  have ht := hz.row r
  obtain ⟨m,hm,hp,depths⟩ := h s hz.stop (z s).d ht.2.2.1 ht
  have hu := hp.1
  have hreal : z (s+m) = realPath x D (s+m) := by
    apply hz.actual _ le_rfl hu
    intro hd hd'
    rcases hp.2 with h|h <;> omega
  have hdep : (z (s+m)).d < 63 := by rw [hreal]; exact r.strict _ hu
  obtain ⟨L,hL,W,_,hprobe,test⟩ := depths _ hdep
  have hright : RightLive cut (s+m) (z (s+m)).d (z (s+m)).x L := by
    rcases hprobe.2 with h'|h'
    · intro j hj hj'; omega
    · have hsmall : s+m < 804 := by rcases hp.2 with hh|hh <;> omega
      exact hn.right hz.chain hs (by omega) hsmall (by omega) (by have := hprobe.1; omega)
  have hscreen := (hz.chain.right (Nat.le_add_right s m) hprobe.1).screen le_rfl
  have hv : JBox 112 (s+m) (z (s+m)).d (z (s+m)).x := by
    rw [hreal]; exact r.box _ hu
  have ho := (hz.chain.valid (s+m) (by omega) hu).1
  have hy : 2*((z (s+m)).x/2)+1 = (z (s+m)).x := by omega
  have hscan := test ((z (s+m)).x/2) hv.2 hv.1
  dsimp only at hscan
  rw [hy] at hscan
  obtain ⟨C,hC,hw,he⟩ := hn.word hz.chain hs hp hm
  have hle : (z s).x ≤ 2^(halvings m s (z s).d (z (s+m)).d)*(z (s+m)).x := by
    rw [he]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^m)).trans (Nat.le_add_right _ _)
  have hx := hscan C hC hw _ hle he (hz.chain.valid s le_rfl hz.stop.le).2
    (hz.mask r hf) hright hscreen
  rw [hreal] at hx
  exact r.uncleared _ hu hx

theorem late_peak (h : Data G H N) (hN : 483615333368467 ≤ N)
    (hs : Safe cut) (hf : ValidCosts F) (hc : Coverage cut F)
    (hw : 0 < w) (hn : 0 < n) (hr : ordinary^[n] w = w)
    (hne : w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 4) :
    ∃ t < n, 2^112 < ordinary^[t] w := by
  by_contra! hmax
  obtain ⟨x,a,D,r⟩ := original h hw hn hr hne hmax hN
  exact excluded r hs hf hc

#print axioms LocalAges.tagged
#print axioms LocalAges.safe
#print axioms JBox.base_le
#print axioms Witness.mask
#print axioms Unpruned.word
#print axioms excluded
#print axioms late_peak
end Winding.CombLate
