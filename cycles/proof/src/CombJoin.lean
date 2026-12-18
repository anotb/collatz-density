import CombAddress

/-!
# Exact trit and binary coordinates of a wrapped midpoint

The trit calculation takes the residue modulo P*M before division by
P. The binary calculation accounts for the high part of P*b in the
shortcut jump. All arithmetic is on natural numbers.
-/
namespace Winding.Comb.Address
open Shift

def subMod (M x y : ℕ) : ℕ := (x%M+M-y%M)%M

def source (P M A C Y : ℕ) : ℕ := subMod (P*M) (2^A*(2*Y+1)) C / P

def trit (M U x₀ shift b₀ : ℕ) : ℕ := (U*x₀%M+M+shift%M-b₀%M)%M

def low (P R b : ℕ) : ℕ := 2*(P*b%R)+1

variable {P R Y M A C U I J w y x b₀ b k shift q L : ℕ}

private theorem subMod_add (hm : 0 < M) (x y : ℕ) :
    subMod M x y + y ≡ x [MOD M] := by
  have h := (Nat.mod_modEq (x%M+M-y%M) M).add (Nat.mod_modEq y M).symm
  rw [Nat.sub_add_cancel (by have := Nat.mod_lt y hm; omega)] at h
  exact h.trans (Nat.add_modEq_right.trans (Nat.mod_modEq x M))

theorem source_step (hp : 0 < P) (hm : 0 < M)
    (hy : y = Y+P*k) (he : 2^A*(2*y+1) = P*w+C) :
    source P M A C Y + 2^(A+1)*k ≡ w [MOD M] := by
  let N := subMod (P*M) (2^A*(2*Y+1)) C
  have hN : N+C ≡ 2^A*(2*Y+1) [MOD P*M] := subMod_add (by positivity) _ _
  have ht : N+P*(2^(A+1)*k) ≡ P*w [MOD P*M] := by
    apply Nat.ModEq.add_right_cancel' C
    rw [add_right_comm,← he,hy]
    rw [show 2^A*(2*(Y+P*k)+1) = 2^A*(2*Y+1)+P*(2^(A+1)*k) by rw [pow_succ]; ring]
    exact hN.add_right _
  have hd : P ∣ N := by
    have hh : N ≡ 0 [MOD P] :=
      ((Nat.add_modEq_left_iff.mpr (dvd_mul_right P _)).symm.trans
        (ht.of_dvd (dvd_mul_right P M))).trans (dvd_mul_right P w).modEq_zero_nat
    exact Nat.modEq_zero_iff_dvd.mp hh
  apply Nat.ModEq.mul_left_cancel' hp.ne'
  change P*(N/P+2^(A+1)*k) ≡ _ [MOD _]
  rw [mul_add,Nat.mul_div_cancel' hd]
  exact ht

theorem trit_step (hm : 0 < M) (h : shift+b = b₀+k) (U x₀ : ℕ) :
    trit M U x₀ shift b₀ + b ≡ U*x₀+k [MOD M] := by
  have ht : trit M U x₀ shift b₀ + b₀ ≡ U*x₀+shift [MOD M] := by
    have hh := (Nat.mod_modEq (U*x₀%M+M+shift%M-b₀%M) M).add (Nat.mod_modEq b₀ M).symm
    rw [Nat.sub_add_cancel (by have := Nat.mod_lt b₀ hm; omega)] at hh
    exact hh.trans ((Nat.add_modEq_right.trans (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _))
  apply Nat.ModEq.add_right_cancel' b₀
  rw [add_right_comm,add_assoc (U*x₀),add_comm k,← h,← add_assoc (U*x₀)]
  exact ht.add_right b

/-- The residue of the original source at a joined address. -/
theorem trit_source (hp : 0 < P) (hm : 0 < M)
    (hu : 2^(A+1)*U ≡ 1 [MOD M])
    (hy : y = Y+P*k) (he : 2^A*(2*y+1) = P*w+C) (hs : shift+b = b₀+k) :
    w ≡ 2^(A+1)*(trit M U (source P M A C Y) shift b₀+b) [MOD M] := by
  have h := (trit_step hm hs U (source P M A C Y)).mul_left (2^(A+1))
  rw [mul_add (2^(A+1)) (U*_ ),← mul_assoc (2^(A+1)) U] at h
  have ht := h.trans ((hu.mul_right _).add_right _)
  rw [one_mul] at ht
  exact ((ht.trans (source_step hp hm hy he))).symm

theorem bad_class {a r : ℕ} (hm : 3 ∣ M) (hu : a*U ≡ 1 [MOD M])
    (he : w ≡ a*(r+b) [MOD M]) :
    w%3 = 0 ↔ b%3 = (3-r%3)%3 := by
  have h : w ≡ a*(r+b) [MOD 3] := he.of_dvd hm
  have hi := (hu.of_dvd hm).mul_right (r+b)
  rw [one_mul,show a*U*(r+b) = U*(a*(r+b)) by ring] at hi
  have hw : U*w ≡ r+b [MOD 3] := (h.mul_left U).trans hi
  constructor
  · intro hz
    have hd : 3 ∣ U*w := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hz) _
    have hh : (r+b)%3 = 0 := hw.symm.trans hd.modEq_zero_nat
    omega
  · intro hb
    have hd : 3 ∣ r+b := Nat.dvd_of_mod_eq_zero (by omega)
    exact h.trans (dvd_mul_of_dvd_right hd a).modEq_zero_nat

/-- At a right residue x, the affine correction of its parity word
recovers x modulo 2^L by inverse multiplication. -/
theorem binary_inverse (h : coeff x L * I ≡ 1 [MOD 2^L]) :
    subMod (2^L) 0 (offset x L * I) = x%2^L := by
  have ht : coeff x L*x + offset x L ≡ 0 [MOD 2^L] := by
    unfold coeff
    rw [← affine]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have hh := ht.mul_right I
  rw [add_mul,zero_mul,show coeff x L*x*I = coeff x L*I*x by ring] at hh
  have h₀ := h.mul_right x
  rw [one_mul] at h₀
  have hs := (h₀.symm.add_right (offset x L*I)).trans hh
  have hm : subMod (2^L) 0 (offset x L*I) ≡ x [MOD 2^L] :=
    Nat.ModEq.add_right_cancel' _ ((subMod_add (by positivity) _ _).trans hs.symm)
  exact (Nat.mod_eq_of_modEq hm.symm (Nat.mod_lt _ (by positivity))).symm

theorem low_address (hj : P*J ≡ 1 [MOD R]) (hb : b < R) :
    addr R J (low P R b/2) = b := by
  unfold low addr
  rw [show (2*(P*b%R)+1)/2 = P*b%R by omega]
  have hh := hj.mul_right b
  rw [one_mul,show P*J*b=P*b*J by ring] at hh
  exact Nat.mod_eq_of_modEq (((Nat.mod_modEq _ _).mul_right J).trans hh) hb

/-- The exact right endpoint. The term floor(P*b/R) must be added to
the carry even though the right word itself uses only the low bits. -/
theorem binary_jump (hr : 2*R = 2^L) (hy : y = R*q+P*b) :
    (2*y+1)%2^L = low P R b ∧
    shortcut^[L] (2*y+1) =
      3^(oddCount (low P R b) L)*(q+P*b/R) + shortcut^[L] (low P R b) := by
  have hp : 0 < R := by
    have : 0 < (2 : ℕ)^L := by positivity
    omega
  have hlow : low P R b < 2^L := by
    have := Nat.mod_lt (P*b) hp
    unfold low
    omega
  have he : 2*y+1 = low P R b + 2^L*(q+P*b/R) := by
    rw [hy,← hr,low]
    have hh := Nat.div_add_mod (P*b) R
    calc
      _ = 2*(R*q+(R*(P*b/R)+P*b%R))+1 := by rw [hh]
      _ = _ := by ring
  have hm : (2*y+1)%2^L = low P R b := by
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlow]
  have hd : (2*y+1)/2^L = q+P*b/R := by
    rw [he,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlow,zero_add]
  exact ⟨hm,by rw [jump,hm,hd,coeff]⟩

#print axioms source_step
#print axioms trit_source
#print axioms bad_class
#print axioms binary_inverse
#print axioms low_address
#print axioms binary_jump
end Winding.Comb.Address

namespace Winding.Comb
open Address History History.OpenPath Ordinary

/-- A row to check by sorting the right addresses and joining the intervals
for each left word. The trit mask reads the reconstructed source residue.
There is no quantifier over the original source or over the unwrapped y. -/
def SegmentTest (B t d m h k L A C P R lo hi M I J U : ℕ) (F : Costs) : Prop :=
  let Y := first P I C lo
  let b₀ := addr R J Y
  let E := width P hi Y
  advance P lo (residueY P I C) ≤ min (P-1) (hi-lo) →
    ∀ shift ≤ b₀+E, R ∣ shift →
    ∀ b < R, start b₀ shift 0 ≤ b → b < finish b₀ E shift R →
      let y := rebuild P R Y b₀ shift b
      let r := trit M U (source P M A C Y) shift b₀
      b%3 ≠ (3-r%3)%3 →
      Gate F B t d k (2^(A+1)*(r+b)) →
      Screen (t+m) h ((2*y+1) % 2^L) L → Clear B (2*y+1)

def Wrapped (B : ℕ) (F : Costs) : Prop :=
  ∀ t < stop B, ∀ d < B-49, Crossing B t d →
    ∃ m ≤ 36, t+m ≤ stop B ∧
      ∀ h < B-49, ∃ k ≤ 14, ∃ L ≤ 242, t+m+L ≤ stop B ∧
        let A := halvings m t d h
        let lo := bottom B (t+m) h
        let hi := top B (t+m) h
        let P := 3^m
        let M := 3^(k+1)
        ∀ C ≤ 2^A*(2*hi+1), Word m t d h A C →
        ∃ l ≤ 49, ∃ I ≤ P, ∃ J ≤ 2^l, ∃ U ≤ M,
          P*2^l ≤ lo ∧ 2^(A+1)*I ≡ 1 [MOD P] ∧
          P*J ≡ 1 [MOD 2^l] ∧ 2^(A+1)*U ≡ 1 [MOD M] ∧
          SegmentTest B t d m h k L A C P (2^l) lo hi M I J U F

variable {B z n : ℕ} {F : Costs}

theorem Wrapped.scan (hw : Wrapped B F) : Scan B F := by
  intro t ht d hd ht'
  obtain ⟨m,hm,hm',depths⟩ := hw t ht d hd ht'
  refine ⟨m,hm,hm',?_⟩
  intro h hh
  obtain ⟨k,hk,L,hL,hL',cases'⟩ := depths h hh
  refine ⟨k,hk,L,hL,hL',?_⟩
  intro y _ hlo hhi
  dsimp only
  intro C hc word w _ he hu hg hr
  have hc' : C ≤ 2^(halvings m t d h)*(2*top B (t+m) h+1) :=
    hc.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨l,_,I,_,J,_,U,_,hlow,hI,hJ,hU,test⟩ := cases' C hc' word
  have hp : (3^m : ℕ)%2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨hv,s,hs,hs',hb,hrec,stripe,j,_,hy,hwrap⟩ :=
    locate hp (by positivity) hlow hI hJ hlo hhi he
  obtain ⟨ha,ha'⟩ := stripe 0 _ (Nat.zero_le _) hb
  have htr := trit_source (by positivity) (by positivity) hU hy he hwrap
  have hbad := bad_class (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hU htr
  have htest := test hv s hs hs' _ hb ha ha'
  dsimp only at htest
  rw [hrec] at htest
  refine htest (fun h => hu (hbad.mpr h)) ?_ hr
  unfold Gate at hg ⊢
  unfold Nat.ModEq at htr
  rwa [← htr]

theorem wrapped_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hv : ValidCosts F) (hc : Wrapped B F) (hz : 0 < z) (hn : Nonsettling z)
    (s : ℕ) (hs' : 0 < s) :
    ∃ t, s ≤ oddVisits z t ∧ oddVisits z t < s+span B ∧
      ordinary^[t] z % 2 = 1 ∧ 2^B < ordinary^[t+1] z :=
  scan_window hs hm hB hv hc.scan hz hn s hs'

theorem wrapped_cycle (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hv : ValidCosts F) (hc : Wrapped B F) (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (he : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^B < ordinary^[t] z :=
  scan_cycle hs hm hB hv hc.scan hz hn hr he

#print axioms Wrapped.scan
#print axioms wrapped_window
#print axioms wrapped_cycle
end Winding.Comb
