import LateResidue

/-!
# The two word tests at a latest witness

The two trit labels start separately at zero. A midpoint's right test
uses the partial shortcut time at every pending odd input, including
the final word boundary where the gap may be unfinished.
-/
namespace Winding.CombLate
open Comb History History.OpenPath Shift

abbrev N3 : ℕ := 6561
abbrev Cuts := ℕ → ℕ → ℕ → ℕ

def inv : ℕ → ℕ
  | 0 => 1
  | j+1 => (inv j + inv j%2*N3)/2

def next (v d X : ℕ) : ℕ :=
  let I := inv (beta v)
  ((3*I%N3)*X+(2^d*I)%N3)%N3

/-- Only actual rejections need an alternate witness. A table may miss
legal opportunities to prune. -/
def Safe (cut : Cuts) : Prop :=
  ∀ o < 804, ∀ j, 1 ≤ j → j ≤ 50 → ∀ X < N3,
    cut o (o+j) X < (o+j)/32 → Cut o (o+j) (cut o (o+j) X) X

def code (z : ℕ → State) (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => next (o+j) (z (o+j)).d (code z o j)

def image (z : ℕ → State) (o v : ℕ) : ℕ := code z o (v-o)

/-- The affine constant uses precisely the surviving left word. -/
def LeftLive (cut : Cuts) (o : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, d, _, h, A, C => d = h ∧ A = 0 ∧ C = 0
  | m+1, s, d, X, h, A, C =>
      ∃ g ≤ A, ∃ f < (s+1)/32, ∃ E ≤ C, 0 < g ∧ c s+d+g = c (s+1)+f ∧
        f < cut o (s+1) (next s d X) ∧
        C = 3^m + 2^g*E ∧ LeftLive cut o m (s+1) f (next s d X) h (A-g) E

def rightCode (u h x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let r := oddCount x j
    let X := rightCode u h x j
    if shortcut^[j] x%2 = 1 then next (u+r) (c u+h+j-c (u+r)) X else X

def RightLive (cut : Cuts) (u h x L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L →
    let r := oddCount x j
    let cap := cut u (u+r) (rightCode u h x j)
    0 < cap ∧ c u+h+j < c (u+r)+cap

variable {s t v o u i j m L : ℕ} {z : ℕ → State} {cut : Cuts}

theorem inverse (j : ℕ) : 2^j*inv j ≡ 1 [MOD N3] := by
  induction j with
  | zero => exact Nat.ModEq.rfl
  | succ j ih =>
    have ht : 2*inv (j+1) = inv j + inv j%2*N3 := by
      rw [inv]
      unfold N3
      omega
    rw [pow_succ,mul_assoc,ht,mul_add,← mul_assoc (2^j) (inv j%2)]
    exact Nat.add_mul_modulus_modEq_iff.mpr ih

theorem next_advance (v d X : ℕ) : Advance v d X (next v d X) := by
  let I := inv (beta v)
  have hv : next v d X ≡ (3*X+2^d)*I [MOD N3] := by
    have ht : (3*I%N3)*X + (2^d*I)%N3 ≡ 3*I*X+2^d*I [MOD N3] :=
      ((Nat.mod_modEq _ _).mul_right X).add (Nat.mod_modEq _ _)
    rw [show (3*X+2^d)*I = 3*I*X+2^d*I by ring]
    exact (Nat.mod_modEq _ _).trans ht
  have he := (inverse (beta v)).mul_right (3*X+2^d)
  rw [one_mul,show 2^beta v*inv (beta v)*(3*X+2^d) = 2^beta v*((3*X+2^d)*I) by
    unfold I; ring] at he
  exact (hv.mul_left _).trans he

theorem image_succ (z : ℕ → State) (ho : o ≤ i) :
    image z o (i+1) = next i (z i).d (image z o i) := by
  rw [image,show i+1-o=i-o+1 by omega,code,Nat.add_sub_of_le ho,image]

theorem image_small (z : ℕ → State) (o v : ℕ) : image z o v < N3 := by
  unfold image
  cases v-o with
  | zero => exact (by decide : 0 < N3)
  | succ j => rw [code]; exact Nat.mod_lt _ (by decide)

theorem Unpruned.above (hn : Unpruned s z) (hc : Chain z s T) (hs : Safe cut)
    (hso : s ≤ o) (ho : o < 804) (h₁ : o < v) (h₂ : v ≤ o+50) (h₃ : v ≤ T) :
    (z v).d < cut o v (image z o v) := by
  have htr : Trace z o v (image z o) := by
    intro i hi _
    rw [image_succ z hi]
    exact next_advance _ _ _
  by_contra! h
  have hb := hc.below v (by omega) h₃
  have hh := hs o ho (v-o) (by omega) (by omega) _ (image_small z o v)
  rw [Nat.add_sub_of_le h₁.le] at hh
  exact hn.no_cut hc hso h₃ htr h (hh (by omega))

theorem Unpruned.left (hn : Unpruned s z) (hc : Chain z s T) (hs : Safe cut)
    (ho : s < 804) (h₁ : s ≤ t) (h₂ : t+m ≤ s+50) (h₃ : t+m ≤ T) :
    ∃ A C : ℕ, LeftLive cut s m t (z t).d (image z s t) (z (t+m)).d A C ∧
      c t+(z t).d+A = c (t+m)+(z (t+m)).d ∧
      2^A*(z (t+m)).x = 3^m*(z t).x+C := by
  induction m generalizing t with
  | zero => exact ⟨0,0,⟨rfl,rfl,rfl⟩,by simp,by simp⟩
  | succ m ih =>
    have ht : t+1 ≤ T := by omega
    obtain ⟨g,hg,hg',he⟩ := hc.edge t h₁ ht
    obtain ⟨A,C,hword,ha,hv⟩ := ih (t := t+1) (by omega) (by omega) (by omega)
    have hp := hn.above hc hs le_rfl ho (v := t+1) (by omega) (by omega) ht
    rw [image_succ z h₁] at hp hword
    rw [show t+(m+1)=t+1+m by omega]
    refine ⟨g+A,3^m+2^g*C,?_,by omega,?_⟩
    · refine ⟨g,by omega,(z (t+1)).d,hc.below _ (by omega) ht,C,?_,hg,he,hp,rfl,?_⟩
      · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^g)).trans (Nat.le_add_left _ _)
      · rwa [Nat.add_sub_cancel_left]
    · rw [pow_add,mul_assoc,hv,pow_succ]
      calc
        _ = 3^m*(2^g*(z (t+1)).x)+2^g*C := by ring
        _ = _ := by rw [hg']; ring

/-- At every shortcut, the exact odd state is still p halvings away.
The depth at the pending odd date is the partial depth plus p. -/
theorem Chain.pending (hc : Chain z s T) (hu : s ≤ u) (hj : u+j ≤ T) :
    let r := oddCount (z u).x j
    ∃ p : ℕ, shortcut^[j] (z u).x = 2^p*(z (u+r)).x ∧
      c u+(z u).d+j+p = c (u+r)+(z (u+r)).d ∧
      rightCode u (z u).d (z u).x j = image z u (u+r) := by
  induction j with
  | zero => exact ⟨0,by simp,by simp,by simp [rightCode,image,code]⟩
  | succ j ih =>
    obtain ⟨p,hx,hd,hcode⟩ := ih (by omega)
    let r := oddCount (z u).x j
    have hr : r ≤ j := odd_bound _ _
    have hv : u+r < T := by omega
    have ho : (z (u+r)).x%2 = 1 := (hc.valid _ (by omega) hv.le).1
    dsimp only
    rw [rightCode,oddCount_succ,Function.iterate_succ_apply',hx,hcode]
    cases p with
    | zero =>
      rw [pow_zero,one_mul,ho,ite_eq_left rfl]
      obtain ⟨g,hg,hg',he⟩ := hc.edge (u+r) (by omega) hv
      have heq : shortcut (z (u+r)).x = 2^(g-1)*(z (u+r+1)).x := by
        rw [shortcut,ho,ite_eq_right (by decide),← hg',
          show g=(g-1)+1 by omega,pow_succ',mul_assoc,Nat.sub_add_cancel hg]
        omega
      change c u+(z u).d+j+0 = c (u+r)+(z (u+r)).d at hd
      change ∃ p : ℕ, shortcut (z (u+r)).x = 2^p*(z (u+(r+1))).x ∧
        c u+(z u).d+(j+1)+p = c (u+(r+1))+(z (u+(r+1))).d ∧
        next (u+r) (c u+(z u).d+j-c (u+r)) (image z u (u+r)) = image z u (u+(r+1))
      rw [← Nat.add_assoc u r]
      exact ⟨g-1,heq,by omega,by
        rw [image_succ z (show u ≤ u+r by omega),
          show c u+(z u).d+j-c (u+r) = (z (u+r)).d by omega]⟩
    | succ p =>
      rw [pow_succ',mul_assoc,show 2*(2^p*(z (u+r)).x)%2 = 0 by omega,add_zero,
        ite_eq_right (by decide)]
      exact ⟨p,by rw [shortcut,ite_eq_left (by omega)]; omega,by omega,rfl⟩

theorem Chain.right (hc : Chain z s T) (hu : s ≤ u) (hL : u+L ≤ T) :
    Right u (z u).d (z u).x L := by
  intro j hj
  obtain ⟨p,hx,hd,_⟩ := hc.pending hu (j := j) (by omega)
  have hr := odd_bound (z u).x j
  dsimp only
  constructor
  · intro h
    have := hc.below (u+oddCount (z u).x j) (by omega) (by omega)
    omega
  · intro h
    cases p with
    | zero => omega
    | succ p => rw [hx,pow_succ',mul_assoc] at h; omega

theorem Unpruned.right (hn : Unpruned s z) (hc : Chain z s T) (hs : Safe cut)
    (hu : s ≤ u) (ho : u < 804) (hL : L ≤ 50) (ht : u+L ≤ T) :
    RightLive cut u (z u).d (z u).x L := by
  intro j hj hj'
  have hr := odd_bound (z u).x j
  have hp : 0 < oddCount (z u).x j := by
    have h := oddCount_add (z u).x 1 (j-1)
    rw [Nat.add_sub_of_le hj,oddCount_one,(hc.valid u hu (by omega)).1] at h
    omega
  obtain ⟨p,_,hd,ha⟩ := hc.pending hu (j := j) (by omega)
  have hb := hn.above hc hs hu ho (v := u+oddCount (z u).x j)
    (by omega) (by omega) (by omega)
  dsimp only
  rw [ha]
  constructor <;> omega

#print axioms inverse
#print axioms next_advance
#print axioms Unpruned.above
#print axioms Unpruned.left
#print axioms Chain.pending
#print axioms Chain.right
#print axioms Unpruned.right
end Winding.CombLate
