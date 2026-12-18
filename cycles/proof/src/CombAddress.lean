import CombScan

/-!
# Exact modular addresses and interval wrapping

P is the odd left modulus 3^m. R is the binary address count 2^(L-1).
A stipulated inverse is checked by a single modular multiplication.
The formulas include modulus 1 and permit an arbitrary number of wraps.
-/
namespace Winding.Comb.Address
open Shift

def residueY (P I C : ℕ) : ℕ := ((C%P)*I%P+(P-1)/2)%P
def advance (P lo z : ℕ) : ℕ := (z+P-lo%P)%P
def first (P I C lo : ℕ) : ℕ := lo+advance P lo (residueY P I C)
def addr (R J y : ℕ) : ℕ := y*J%R
def width (P hi Y : ℕ) : ℕ := (hi-Y)/P
def start (b₀ shift cut₀ : ℕ) : ℕ := max (cut₀+shift) b₀ - shift
def finish (b₀ E shift cut₁ : ℕ) : ℕ := min (cut₁+shift) (b₀+E+1) - shift
def carry (P R Y b₀ shift : ℕ) : ℕ := (Y+P*shift-P*b₀)/R
def rebuild (P R Y b₀ shift b : ℕ) : ℕ := R*carry P R Y b₀ shift + P*b

variable {P R I J A C lo hi y z w Y b₀ b shift E cut₀ cut₁ : ℕ}

/-- Inverse left slope times the additive constant, with the half-unit
offset for the odd coordinate 2y+1. -/
theorem left_residue (hp : P%2 = 1) (hi : 2^(A+1)*I ≡ 1 [MOD P])
    (he : 2^A*(2*y+1) = P*w+C) :
    y ≡ residueY P I C [MOD P] := by
  have ha : 2^A*(2*y+1) ≡ C [MOD P] := by rw [he]; exact Nat.ModEq.modulus_mul_add
  have h₁ : 2^(A+1)*I*y ≡ y [MOD P] := by simpa only [one_mul] using hi.mul_right y
  have h₂ : 2^(A+1)*I*((P-1)/2) ≡ (P-1)/2 [MOD P] := by
    simpa only [one_mul] using hi.mul_right ((P-1)/2)
  have h₃ : 2^A*(2*y+1)*I + 2^(A+1)*I*((P-1)/2) = 2^(A+1)*I*y + P*(2^A*I) := by
    calc
      _ = 2^(A+1)*I*y + (2*((P-1)/2)+1)*(2^A*I) := by rw [pow_succ]; ring
      _ = _ := by rw [show 2*((P-1)/2)+1 = P by omega]
  have h₄ : 2^A*(2*y+1)*I + 2^(A+1)*I*((P-1)/2) ≡ y [MOD P] := by
    rw [h₃]
    exact Nat.add_modulus_mul_modEq_iff.mpr h₁
  have hc : C*I ≡ C%P*I%P [MOD P] :=
    ((Nat.mod_modEq C P).symm.mul_right I).trans (Nat.mod_modEq _ _).symm
  exact h₄.symm.trans ((((ha.mul_right I).trans hc).add h₂).trans (Nat.mod_modEq _ _).symm)

theorem first_hit (hp : 0 < P) (hl : lo ≤ y) (hh : y ≤ hi) (he : y ≡ z [MOD P]) :
    advance P lo z ≤ min (P-1) (hi-lo) ∧
      ∃ k ≤ width P hi (lo+advance P lo z), y = lo+advance P lo z+P*k := by
  have hv : advance P lo z < P := Nat.mod_lt _ hp
  have hz : lo+advance P lo z ≡ y [MOD P] := by
    have ha : lo+advance P lo z ≡ lo%P+(z+P-lo%P) [MOD P] :=
      (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    rw [Nat.add_sub_of_le ((Nat.mod_lt lo hp).le.trans (Nat.le_add_left P z))] at ha
    exact ha.trans (Nat.add_modEq_right.trans he.symm)
  have hle := hz.le_of_lt_add (by omega)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hz
  refine ⟨by omega,k,(Nat.le_div_iff_mul_le hp).mpr ?_,hk⟩
  rw [mul_comm]
  omega

theorem addr_mul (hj : P*J ≡ 1 [MOD R]) (y : ℕ) :
    P*addr R J y ≡ y [MOD R] := by
  have he := hj.mul_right y
  rw [one_mul,show P*J*y = P*(y*J) by ring] at he
  exact ((Nat.mod_modEq _ _).mul_left _).trans he

theorem addr_step (hj : P*J ≡ 1 [MOD R]) (Y k : ℕ) :
    addr R J (Y+P*k) = (addr R J Y+k)%R := by
  have ht := hj.mul_right k
  rw [one_mul,show P*J*k = P*k*J by ring] at ht
  unfold addr
  rw [add_mul]
  exact (Nat.mod_modEq _ _).symm.add ht

/-- A segment is half-open. Intersecting with an optional address stripe
works for the last partial segment and for every interior wrap. -/
theorem stripe_iff :
    start b₀ shift cut₀ ≤ b ∧ b < finish b₀ E shift cut₁ ↔
      cut₀ ≤ b ∧ b < cut₁ ∧ b₀ ≤ shift+b ∧ shift+b ≤ b₀+E := by
  unfold start finish
  omega

theorem wrap (hr : 0 < R) (hj : P*J ≡ 1 [MOD R]) {k : ℕ} (hk : k ≤ E)
    (he : y = Y+P*k) (hb : b = addr R J y) (h₀ : b₀ = addr R J Y) :
    ∃ s ≤ b₀+E, R ∣ s ∧ s+b = b₀+k ∧ b < R ∧
      ∀ l u : ℕ, l ≤ b → b < u → start b₀ s l ≤ b ∧ b < finish b₀ E s u := by
  have ht : b = (b₀+k)%R := by rw [hb,h₀,he,addr_step hj]
  have hb' : b < R := by rw [ht]; exact Nat.mod_lt _ hr
  let s := R*((b₀+k)/R)
  have hs : s+b = b₀+k := by rw [ht]; exact Nat.div_add_mod _ _
  refine ⟨s,by omega,dvd_mul_right _ _,hs,hb',?_⟩
  exact fun l u hl hu => stripe_iff.mpr ⟨hl,hu,by omega,by omega⟩

/-- No natural subtraction truncates the carry when the interval starts
at least one full product of the two moduli above zero. -/
theorem carry_exact (hr : 0 < R) (hj : P*J ≡ 1 [MOD R]) (hY : P*R ≤ Y)
    (h₀ : b₀ = addr R J Y) (hs : R ∣ shift) :
    R*carry P R Y b₀ shift + P*b₀ = Y+P*shift := by
  have hb : b₀ < R := by rw [h₀]; exact Nat.mod_lt _ hr
  have hl : P*b₀ ≤ Y+P*shift :=
    ((Nat.mul_le_mul_left P hb.le).trans hY).trans (Nat.le_add_right _ _)
  have hm : P*b₀ ≡ Y+P*shift [MOD R] := by
    rw [h₀]
    exact (addr_mul hj Y).trans (Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right hs _))
  rw [carry,Nat.mul_div_cancel' hm.dvd',Nat.sub_add_cancel hl]

theorem recover (hr : 0 < R) (hj : P*J ≡ 1 [MOD R]) (hY : P*R ≤ Y)
    (h₀ : b₀ = addr R J Y) (hs : R ∣ shift) {k : ℕ} (he : shift+b = b₀+k) :
    rebuild P R Y b₀ shift b = Y+P*k := by
  have ht := carry_exact hr hj hY h₀ hs
  have hv := congrArg (fun t => P*t) he
  simp only [mul_add] at hv
  unfold rebuild
  omega

/-- Every enumerated address reconstructs an integer in the original
interval and the address recovers itself under inverse multiplication. -/
theorem sound (hp : 0 < P) (hr : 0 < R) (hj : P*J ≡ 1 [MOD R]) (hY : P*R ≤ Y)
    (hy : Y ≤ hi) (h₀ : b₀ = addr R J Y) (hs : R ∣ shift)
    (hcut : cut₁ ≤ R)
    (hb : start b₀ shift cut₀ ≤ b ∧ b < finish b₀ (width P hi Y) shift cut₁) :
    let y := rebuild P R Y b₀ shift b
    Y ≤ y ∧ y ≤ hi ∧ y ≡ Y [MOD P] ∧ addr R J y = b := by
  obtain ⟨_,hu,hl,hh⟩ := stripe_iff.mp hb
  let k := shift+b-b₀
  have he : shift+b = b₀+k := by unfold k; omega
  have hk : k ≤ width P hi Y := by unfold k; omega
  have hle := (Nat.le_div_iff_mul_le hp).mp hk
  rw [mul_comm] at hle
  dsimp only
  rw [recover hr hj hY h₀ hs he]
  refine ⟨by omega,by omega,Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _),?_⟩
  rw [addr_step hj,← h₀,← he]
  exact Nat.mod_eq_of_modEq (Nat.add_modEq_right_iff.mpr hs) (hu.trans_le hcut)

/-- The scanner uses b = P⁻¹ y mod R and stores a carry and a half-open
interval per wrap. Every legal midpoint admits such a segment. -/
theorem locate (hp : P%2 = 1) (hr : 0 < R) (hlo : P*R ≤ lo)
    (hi' : 2^(A+1)*I ≡ 1 [MOD P]) (hj : P*J ≡ 1 [MOD R])
    (hl : lo ≤ y) (hh : y ≤ hi) (he : 2^A*(2*y+1) = P*w+C) :
    let Y := first P I C lo
    let b₀ := addr R J Y
    let E := width P hi Y
    let b := addr R J y
    advance P lo (residueY P I C) ≤ min (P-1) (hi-lo) ∧
    ∃ s ≤ b₀+E, R ∣ s ∧ b < R ∧ rebuild P R Y b₀ s b = y ∧
      (∀ l u : ℕ, l ≤ b → b < u → start b₀ s l ≤ b ∧ b < finish b₀ E s u) ∧
      ∃ k ≤ E, y = Y+P*k ∧ s+b = b₀+k := by
  let Y := first P I C lo
  obtain ⟨hv,k,hk,hy⟩ := first_hit (by omega : 0 < P) hl hh (left_residue hp hi' he)
  have hY : P*R ≤ Y := hlo.trans (Nat.le_add_right _ _)
  obtain ⟨s,hs,hd,ht,hb,hstripe⟩ := wrap hr hj hk hy rfl rfl
  exact ⟨hv,s,hs,hd,hb,(recover hr hj hY rfl hd ht).trans hy.symm,hstripe,k,hk,hy,ht⟩

#print axioms left_residue
#print axioms first_hit
#print axioms stripe_iff
#print axioms wrap
#print axioms carry_exact
#print axioms sound
#print axioms locate
end Winding.Comb.Address
