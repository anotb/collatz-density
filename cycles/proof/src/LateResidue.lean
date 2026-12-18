import LateWitness

/-!
# Soundness of the seven-gap trit omission

A new unit residue starts a chain strictly later than the word origin.
Trit propagation forgets the initial residue one trit per odd gap.
Consequently any putative omission has enough precision to undo every
division exactly and recover an actual positive odd unit predecessor.
-/
namespace Winding.CombLate
open Shift Comb

def beta (i : ℕ) : ℕ := c (i+1)-c i
def normalize (q : State) : ℕ := 2^q.d*q.x
def Advance (i d X Y : ℕ) : Prop := 2^(beta i)*Y ≡ 3*X+2^d [MOD 3^8]

/-- A normalized image from an unmasked alternative. Length counts odd gaps. -/
inductive Tagged (t : ℕ) : ℕ → ℕ → ℕ → Prop
  | seed {d X : ℕ} (ht : Target t d) (hu : X%3 ≠ 0) : Tagged t 0 d X
  | grow {j d X e Y : ℕ} (prev : Tagged t j d X) (hl : e < (t+j+1)/32)
      (hg : c (t+j)+d < c (t+j+1)+e) (ha : Advance (t+j) d X Y) :
      Tagged t (j+1) e Y

def Cut (o v e Y : ℕ) : Prop :=
  ∃ t r : ℕ, o < t ∧ 1 ≤ r ∧ r ≤ 7 ∧ t+r = v ∧ Tagged t r e Y

def Trace (z : ℕ → State) (o v : ℕ) (Y : ℕ → ℕ) : Prop :=
  ∀ i, o ≤ i → i < v → Advance i (z i).d (Y i) (Y (i+1))

variable {t v s i o d j e X Y n g : ℕ} {z : ℕ → State} {p q : State}

theorem beta_spec (i : ℕ) : c i + beta i = c (i+1) :=
  Nat.add_sub_of_le (Nat.log_mono_right (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))

private theorem coprime (n d : ℕ) : Nat.Coprime (3^n) (2^d) :=
  ((by decide : Nat.Coprime 3 2).pow_left n).pow_right d

theorem Edge.normal (h : Edge i p q) :
    2^(beta i)*normalize q = 3*normalize p + 2^p.d := by
  obtain ⟨a,_,ha,hg⟩ := h
  unfold normalize
  rw [← mul_assoc,← pow_add,show beta i+q.d = p.d+a by have := beta_spec i; omega,
    pow_add,mul_assoc,ha]
  ring

theorem Tagged.unit (h : Tagged t j d X) : X%3 ≠ 0 := by
  cases h with
  | seed _ hu => exact hu
  | @grow r f Z e' Y' prev hl hg ha =>
    have hh := ha.of_dvd (by decide : 3 ∣ (3 : ℕ)^8)
    intro hbad
    have ht : 2^f ≡ 0 [MOD 3] :=
      Nat.ModEq.modulus_mul_add.symm.trans
        (hh.symm.trans (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hbad) _).modEq_zero_nat)
    have h₁ : 1 ≡ 0 [MOD 3] := by
      apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 3 (2^f) from
        (by decide : Nat.Coprime 3 2).pow_right f)
      rw [mul_one,mul_zero]
      exact ht
    exact (by decide : ¬ 1 ≡ 0 [MOD 3]) h₁

/-- Increasing only the final depth keeps the same normalized image.
This also handles the still-pending odd input at a binary word boundary. -/
theorem Tagged.raise (h : Tagged t j d X) (hj : 0 < j)
    (hd : d ≤ e) (he : e < (t+j)/32) : Tagged t j e X := by
  cases h with
  | seed _ _ => omega
  | grow prev _ hg ha => exact .grow prev he (by omega) ha

theorem Reaches.snoc (h : Reaches t v p) (ht : t ≤ v) (hh : Edge v p q)
    (hq : q.valid) (hb : q.d < (v+1)/32) : Reaches t (v+1) q := by
  obtain ⟨w,hw,hc,he⟩ := h
  let w' := fun i => if i ≤ v then w i else q
  have hlast : w' (v+1) = q := ite_eq_right (by omega)
  have same (i : ℕ) (hi : i ≤ v) : w' i = w i := ite_eq_left hi
  refine ⟨w',by rw [same _ ht]; exact hw,⟨?_,?_,?_⟩,hlast⟩
  · intro i hi hi'
    by_cases ha : i ≤ v
    · rw [same i ha]; exact hc.valid i hi ha
    · rw [show i=v+1 by omega,hlast]; exact hq
  · intro i hi hi'
    by_cases ha : i ≤ v
    · rw [same i ha]; exact hc.below i hi ha
    · rw [show i=v+1 by omega,hlast]; exact hb
  · intro i hi hi'
    by_cases ha : i < v
    · rw [same _ ha.le,same _ ha]
      exact hc.edge i hi ha
    · rw [show i=v by omega,same _ le_rfl,he,hlast]
      exact hh

private theorem undo (hg : 0 < g) (hu : X%3 ≠ 0)
    (hm : 2^d*(2^g*q.x) ≡ 3*X+2^d [MOD 3^(n+2)]) :
    ∃ y, y%2 = 1 ∧ y%3 ≠ 0 ∧ 2^g*q.x = 3*y+1 ∧
        2^d*y ≡ X [MOD 3^(n+1)] := by
  have h₀ : 2^d*(2^g*q.x) ≡ 2^d*1 [MOD 3] := by
    rw [mul_one]
    exact (hm.of_dvd (dvd_pow_self _ (by omega))).trans Nat.ModEq.modulus_mul_add
  have h₁ : 2^g*q.x%3 = 1 :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_right d) h₀
  let y := (2^g*q.x)/3
  have hy : 2^g*q.x = 3*y+1 := by unfold y; omega
  have ho : y%2 = 1 := by
    have hh : 2^g*q.x = 2*(2^(g-1)*q.x) := by
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hg]
    omega
  have he : 2^d*y ≡ X [MOD 3^(n+1)] := by
    rw [hy,show 2^d*(3*y+1)=3*(2^d*y)+2^d by ring,pow_succ' 3 (n+1)] at hm
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hm)
  have hu' : y%3 ≠ 0 := by
    intro h
    have ha : 2^d*y ≡ 0 [MOD 3] := (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _).modEq_zero_nat
    exact hu ((he.of_dvd (dvd_pow_self _ (by omega))).symm.trans ha)
  exact ⟨y,ho,hu',hy,he⟩

theorem Tagged.lift (h : Tagged t j d X) (hj : j ≤ 7)
    (hq : q.valid) (hd : q.d = d) (hm : normalize q ≡ X [MOD 3^(j+1)]) :
    Reaches t (t+j) q := by
  induction h generalizing q with
  | seed ht _ =>
    refine ⟨fun _ => q,by rw [hd]; exact ht,⟨fun _ _ _ => hq,?_,?_⟩,rfl⟩
    · intro i hi hi'; omega
    · intro i hi hi'; omega
  | @grow r f Z e' Y' prev hl hg ha ih =>
    let g := c (t+r+1)+e'-(c (t+r)+f)
    have hg' : 0 < g := by unfold g; omega
    have hgap : c (t+r)+f+g = c (t+r+1)+e' := Nat.add_sub_of_le hg.le
    have hs : 2^f*(2^g*q.x) = 2^(beta (t+r))*normalize q := by
      unfold normalize
      rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,hd,
        show f+g = beta (t+r)+e' by have := beta_spec (t+r); omega]
    have hmod : 2^f*(2^g*q.x) ≡ 3*Z+2^f [MOD 3^(r+2)] := by
      rw [hs]
      exact (hm.mul_left _).trans (ha.of_dvd (pow_dvd_pow 3 (by omega)))
    obtain ⟨y,ho,hu,he,hprev⟩ := undo hg' prev.unit hmod
    have hre := ih (by omega) (q := ⟨y,f⟩) ⟨ho,hu⟩ rfl hprev
    have hedge : Edge (t+r) ⟨y,f⟩ q :=
      ⟨g,hg',he,by change c (t+r)+f+g = c (t+r+1)+q.d; rwa [hd]⟩
    rw [← Nat.add_assoc]
    exact hre.snoc (by omega) hedge hq (by rwa [hd])

/-- A label initialized even to zero is correct through min(j,8) trits. -/
theorem precision (h : Chain z s T) (ho : s ≤ o) (hv : v ≤ T)
    {f : ℕ → ℕ} (hf : Trace z o v f) (hj : o+j ≤ v) :
    normalize (z (o+j)) ≡ f (o+j) [MOD 3^(min j 8)] := by
  induction j with
  | zero => exact Nat.modEq_one
  | succ j ih =>
    have hw := h.edge (o+j) (by omega) (by omega)
    have ht := hf (o+j) (by omega) (by omega)
    have hm := ((ih (by omega)).mul_left' 3).add_right (2^(z (o+j)).d)
    rw [← pow_succ'] at hm
    rw [← Nat.add_assoc]
    apply Nat.ModEq.cancel_left_of_coprime (coprime _ (beta (o+j)))
    rw [hw.normal]
    exact (hm.of_dvd (pow_dvd_pow 3 (by omega))).trans
      (ht.symm.of_dvd (pow_dvd_pow 3 (by omega)))

/-- If a lower depth is cut, so is the actual depth. An alternative found
after restarting at a midpoint still begins after the selected source. -/
theorem Unpruned.no_cut (hp : Unpruned s z) (h : Chain z s T) (ho : s ≤ o)
    (hv : v ≤ T) {f : ℕ → ℕ} (hf : Trace z o v f) (he : e ≤ (z v).d) :
    ¬Cut o v e (f v) := by
  rintro ⟨t,r,ht,hr,hr',heq,hc⟩
  have hs : s < v := by omega
  have hh := hc.raise hr he (by rw [heq]; exact h.below _ hs hv)
  have hv' := precision h ho hv hf (j := v-o) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at hv'
  have hmod : normalize (z v) ≡ f v [MOD 3^(r+1)] :=
    hv'.of_dvd (pow_dvd_pow 3 (by omega))
  have exact_path := hh.lift hr' (h.valid v hs.le hv) rfl hmod
  rw [heq] at exact_path
  exact hp t v (by omega) (by omega) (by omega) hv exact_path

#print axioms Edge.normal
#print axioms Tagged.raise
#print axioms Tagged.lift
#print axioms precision
#print axioms Unpruned.no_cut
end Winding.CombLate
