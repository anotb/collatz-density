import CombWindow

/-!
# A finite test on left constants, binary residues and inverse costs

The scan input uses arbitrary legal left words, even when a particular
word would not yield all the intermediate integer states. The backward
mask only needs to give lower bounds on the cost of legal predecessors.
-/
namespace Winding.Comb
open Shift History History.OpenPath Ordinary

abbrev Costs := ℕ → ℕ → ℕ

def ValidCosts (F : Costs) : Prop :=
  (∀ z < 3, F 0 z = 0) ∧
  ∀ n < 14,
    (∀ z < 3^(n+2), F (n+1) z ≤ 2^(4*(n+1))) ∧
    ∀ z < 3^(n+2), ∀ w < 3^(n+1), w%3 ≠ 0 →
      ∀ e : ℕ, 1 ≤ e → e ≤ 4*(n+1) → 2^e*3^n ≤ 2^(4*(n+1)) →
        2^e*z ≡ 3*w+1 [MOD 3^(n+2)] →
          F (n+1) z ≤ 2^e * max (3^n) (F n w)

def base (B t d : ℕ) : ℕ := numer B t / scale t d

def Gate (F : Costs) (B t d k w : ℕ) : Prop :=
  F k (w % 3^(k+1)) * (base B t d - 2^k) ≤ 3^(k-1)*2^B

/-- A is the total number of halvings. C is the additive term in
2^A * z = 3^m * w + C. The definition prepends the first gap g. -/
def Word : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, d, h, A, C => d = h ∧ A = 0 ∧ C = 0
  | m+1, t, d, h, A, C =>
      ∃ g ≤ A, ∃ f < (t+1)/32, ∃ E ≤ C, 0 < g ∧ c t+d+g = c (t+1)+f ∧
        C = 3^m + 2^g*E ∧ Word m (t+1) f h (A-g) E

def halvings (m t d h : ℕ) : ℕ := c (t+m)+h-(c t+d)

/-- At the end of the binary word only the upper test is made. -/
def Screen (u h r L : ℕ) : Prop :=
  ∀ s ≤ L,
    let j := oddCount r s
    (0 < j → c u+h+s < c (u+j)+(u+j)/32) ∧
    (s < L → shortcut^[s] r%2 = 1 → c (u+j) ≤ c u+h+s)

/-- For each crossing choose one cut shared across all reachable depths.
At each depth the optional inverse mask uses k ≤ 14 predecessors and
the total forward screen length L can include a 192-shortcut continuation. -/
def Scan (B : ℕ) (F : Costs) : Prop :=
  ∀ t < stop B, ∀ d < B-49, Crossing B t d →
    ∃ m ≤ 36, t+m ≤ stop B ∧
      ∀ h < B-49, ∃ k ≤ 14, ∃ L ≤ 242, t+m+L ≤ stop B ∧
        ∀ y ≤ 2^B, bottom B (t+m) h ≤ y → y ≤ top B (t+m) h →
        let z := 2*y+1
        let A := halvings m t d h
        ∀ C ≤ 2^A*z, Word m t d h A C →
          ∀ w ≤ 2^B, 2^A*z = 3^m*w+C → w%3 ≠ 0 → Gate F B t d k w →
            Screen (t+m) h (z % 2^L) L → Clear B z

variable {F : Costs} {B t d h w z n k m A C L u : ℕ}

theorem Interval.base_le (hv : Interval B t d w) (ho : w%2 = 1) : base B t d ≤ w := by
  have hd : 0 < den := by unfold den Q; positivity
  have hs : 0 < scale t d := by unfold scale; positivity
  have ht := hv.1
  change numer B t * (den+1386290) / (2*scale t d*den) ≤ w/2 at ht
  have hn := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*scale t d*den)).mp
    (Nat.lt_succ_of_le ht)
  have hh : numer B t * den < (w+1) * scale t d * den := by
    calc
      _ ≤ numer B t * (den+1386290) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := hn.trans_eq (by rw [Nat.succ_eq_add_one,show w+1 = 2*(w/2+1) by omega]; ring)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_mul_lt_mul_right hh))

private theorem cost_edge (hv : ValidCosts F) (hn : n < 14) {a : ℕ} (ha : 0 < a)
    (hw : w%3 ≠ 0) (he : 2^a*z = 3*w+1) :
    F (n+1) (z % 3^(n+2)) ≤ 2^a * max (3^n) (F n (w % 3^(n+1))) := by
  obtain ⟨cap,step⟩ := hv.2 n hn
  have hz := Nat.mod_lt z (by positivity : 0 < 3^(n+2))
  by_cases h : 2^a*3^n ≤ 2^(4*(n+1))
  · have hh : a ≤ 4*(n+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^n)).trans h)
    have hdiv : 3 ∣ 3^(n+1) := dvd_pow_self _ (by omega)
    apply step _ hz _ (Nat.mod_lt w (by positivity)) (by rw [Nat.mod_mod_of_dvd _ hdiv]; exact hw)
      a ha hh h
    have hl := (Nat.mod_modEq z (3^(n+2))).mul_left (2^a)
    have hr := ((Nat.mod_modEq w (3^(n+1))).mul_left' 3).add_right 1
    rw [← pow_succ'] at hr
    rw [he] at hl
    exact hl.trans hr.symm
  · exact (cap _ hz).trans ((le_of_not_ge h).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))

private theorem inverse_slack {a : ℕ} (ha : 0 < a) (he : 2^a*z = 3*w+1) (n : ℕ) :
    2^a*(z-2^(n+1)) ≤ 3*(w-2^n) := by
  have h2 : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h3 := Nat.mul_le_mul_right (2^n) h2
  have hp : 0 < (2 : ℕ)^n := by positivity
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,he,pow_succ,← mul_assoc]
  omega

theorem Prior.cost (hv : ValidCosts F) (hp : Prior B n z) (ho : z%2 = 1) (hn : n ≤ 14) :
    F n (z % 3^(n+1)) * (z-2^n) ≤ 3^(n-1)*2^B := by
  induction n generalizing z with
  | zero =>
    rw [pow_one,hv.1 _ (Nat.mod_lt _ (by decide)),zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨w,_,a,_,hw,hu,hc,he,prev⟩ := hp
    have ha := positive_gap hw ho he
    have hh := cost_edge hv (by omega : n < 14) ha hu he
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [Nat.add_sub_cancel]
    rcases le_total (F n (w % 3^(n+1))) (3^n) with h | h
    · rw [max_eq_left h,mul_comm (2^a),mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.sub_le z _)).trans (he.le.trans hc))
    · rw [max_eq_right h,mul_comm (2^a),mul_assoc]
      apply (Nat.mul_le_mul_left _ (inverse_slack ha he n)).trans
      cases n with
      | zero =>
        rw [pow_one,hv.1 _ (Nat.mod_lt _ (by decide)),zero_mul]
        exact Nat.zero_le _
      | succ n =>
        have ht := Nat.mul_le_mul_left 3 (ih prev hw (by omega))
        rw [Nat.add_sub_cancel] at ht
        rw [pow_succ' 3 n]
        rw [mul_assoc]
        exact (by rw [mul_left_comm]; exact ht)

private theorem Prior.shorten (hp : Prior B n z) (hk : k ≤ n) : Prior B k z := by
  induction n generalizing k z with
  | zero => rw [show k = 0 by omega]; trivial
  | succ n ih =>
    cases k with
    | zero => trivial
    | succ k =>
      obtain ⟨w,h₁,a,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hp
      exact ⟨w,h₁,a,h₂,h₃,h₄,h₅,h₆,ih h₇ (by omega)⟩

theorem gate_pass (hv : ValidCosts F) (hp : Prior B 14 w) (ho : w%2 = 1)
    (hi : Interval B t d w) (hk : k ≤ 14) : Gate F B t d k w :=
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hi.base_le ho) _)).trans
    (Prior.cost hv (hp.shorten hk) ho hk)

private theorem word_exists (hl : Left B m t d w h z) :
    ∃ A C, Word m t d h A C ∧ c t+d+A = c (t+m)+h ∧ 2^A*z = 3^m*w+C := by
  induction m generalizing t d w with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hl
    exact ⟨0,0,⟨rfl,rfl,rfl⟩,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨v,_,g,_,f,hf,_,hg,hs,he,hnext⟩ := hl
    obtain ⟨a,E,hword,ha,hv⟩ := ih hnext
    refine ⟨g+a,3^m+2^g*E,?_,?_,?_⟩
    · refine ⟨g,by omega,f,hf,E,?_,hg,he,rfl,by rwa [Nat.add_sub_cancel_left]⟩
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^g)).trans (Nat.le_add_left _ _)
    · rw [show t+(m+1) = t+1+m by omega]; omega
    · rw [pow_add,mul_assoc,hv,pow_succ]
      calc
        _ = 3^m*(2^g*v) + 2^g*E := by ring
        _ = _ := by rw [hs]; ring

theorem Left.affine (hl : Left B m t d w h z) :
    ∃ C ≤ 2^(halvings m t d h)*z, Word m t d h (halvings m t d h) C ∧
      2^(halvings m t d h)*z = 3^m*w+C := by
  obtain ⟨A,C,hword,ha,he⟩ := word_exists hl
  rw [show halvings m t d h = A by unfold halvings; omega]
  exact ⟨C,by omega,hword,he⟩

theorem Right.screen (hr : Right u h z L) {l : ℕ} (hl : l ≤ L) :
    Screen u h (z % 2^l) l := by
  intro s hs
  have ho : oddCount z s = oddCount (z % 2^l) s :=
    Nat.pow_right_injective (by decide : 1 < 3) (residue z l s hs).1
  obtain ⟨ha,hb⟩ := hr s (hs.trans hl)
  dsimp only
  rw [← ho]
  refine ⟨ha,?_⟩
  intro hlt hp
  have ho' : oddCount z (s+1) = oddCount (z % 2^l) (s+1) :=
    Nat.pow_right_injective (by decide : 1 < 3) (residue z l (s+1) hlt).1
  rw [oddCount_succ,oddCount_succ,ho,hp] at ho'
  exact hb (Nat.add_left_cancel ho')

theorem Scan.covered (hv : ValidCosts F) (hs : Scan B F) : Covered B := by
  intro t d ht
  obtain ⟨m,hm,hmt,cut⟩ := hs t ht.1 d ht.2.2.1 ht
  refine ⟨m,hm,hmt,?_⟩
  intro h hh y hy w hw ho hu hi hp hl hz hr
  obtain ⟨k,hk,L,hL,hL',test⟩ := cut h hh
  obtain ⟨C,hc,hword,he⟩ := hl.affine
  have hy' : bottom B (t+m) h ≤ y ∧ y ≤ top B (t+m) h := by
    unfold Interval at hz
    rwa [show (2*y+1)/2 = y by omega] at hz
  exact test y hy hy'.1 hy'.2 C hc hword w hw he hu (gate_pass hv hp ho hi hk)
    (hr.screen (by omega))

theorem scan_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hv : ValidCosts F) (hc : Scan B F) (hz : 0 < z) (hn : Nonsettling z)
    (s : ℕ) (hs' : 0 < s) :
    ∃ t, s ≤ oddVisits z t ∧ oddVisits z t < s+span B ∧
      ordinary^[t] z % 2 = 1 ∧ 2^B < ordinary^[t+1] z :=
  ordinary_window hs hm hB (hc.covered hv) hz hn s hs'

theorem scan_cycle (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hv : ValidCosts F) (hc : Scan B F) (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (he : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^B < ordinary^[t] z :=
  ordinary_cycle hs hm hB (hc.covered hv) hz hn hr he

#print axioms Prior.cost
#print axioms gate_pass
#print axioms Left.affine
#print axioms Right.screen
#print axioms Scan.covered
#print axioms scan_window
#print axioms scan_cycle
end Winding.Comb
