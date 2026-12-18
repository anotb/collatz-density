import FourthSteps

/-!
# The finite endpoint argument with a common list of resets

Write j = r+2. A hypothetical failure of the next bound provides a list
of drops of sizes r+1 and r+2. The same list is used after different
first contacts, including the case of zero drops.
-/
namespace Winding.History.OpenPath.Reset.Level
open Slope SlopeOrigin Real Two
noncomputable section

variable {r d K L a : ℤ} {u v b m k n : ℕ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop} {s Z R : ℝ}

def Fits (r : ℤ) (k v b m : ℕ) : Prop :=
  (v:ℤ) - r = (r+1)*m + (r+2)*b ∧
  (k:ℤ) - Q - q*r = span (r+1)*m + span (r+2)*b

theorem list_exists (hk : k = 431166034846567*u + 483615324366283*v)
    (h : (r+1)*u ≤ (v:ℤ)+1) (h' : (v:ℤ)+2 ≤ (r+2)*u) :
    ∃ b m : ℕ, Fits r k v b m := by
  obtain ⟨b,hb⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ (v:ℤ)+1 - (r+1)*u by omega)
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ (r+2)*u - v - 2 by omega)
  refine ⟨b,m,?_⟩
  unfold Fits span q Q
  rw [← hb,← hm,hk]
  push_cast
  constructor <;> ring

theorem Fits.cover (h : Fits r k v b m) (hr : 1 ≤ r) (a : ℤ) :
    offset a k + q*r ≤ a := by
  have h₁ : 0 ≤ span (r+1)*m := mul_nonneg (by unfold span; omega) (by omega)
  have h₂ : 0 ≤ span (r+2)*b := mul_nonneg (by unfold span; omega) (by omega)
  have := h.2
  unfold offset
  omega

theorem Family.translate (h : Family r n J D C)
    (slots : Fits r k v b m) {j c : ℤ}
    (hs : Active n J C (K+j) (a+c))
    (hroom : 4216 ≤ offset a k + q*r + c + J n) :
    Active n J C (K-v+r+j) (offset a k + q*r + c) := by
  obtain ⟨hv,hk⟩ := slots
  have he : offset a k + q*r + c = a+c-(span (r+1)*m + span (r+2)*b) := by
    unfold offset
    omega
  have hl : K-v+r+j = K+j-((r+1)*m+(r+2)*b:ℤ) := by omega
  rw [he] at hroom
  rw [he,hl]
  exact h.shift hs b m hroom

/-- Only the entry estimate, old slope and tilted late estimate refer to
the original finite path. All other hypotheses control integer clocks. -/
structure Ends (n : ℕ) (J : ℕ → ℕ) (D : ℕ → ℤ) (C : ℤ → ℤ → ℕ → Prop)
    (K : ℤ) (k v : ℕ) (s Z R : ℝ) : Prop where
  start : D 0 = K
  enter : ∀ d a : ℤ, s < (M:ℝ)*d + budget - a → C (K+d) a 0
  total : J n + 1 = k
  initial : 0 ≤ s
  terminal : s ≤ Z
  margin : R < 56650000000000
  old : OldEnd n D K v Z R
  fine : FineEnd n C K k v Z R

def Price (a : ℤ) (Z R : ℝ) (d : ℤ) : Prop :=
    Z < (budget:ℝ) - Q - a + 66384675633717*d + R

theorem Ends.cost (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (hd : d ≤ r)
    (ht : Active n J C (K-v+d) (offset a k + q*d)) :
    Price a Z R d := by
  have hr := h.low
  obtain ⟨i,hi,_,_,hc,hdrop|hlate⟩ := h.stop_at (d := r+2) (by omega) le_rfl
    (active_entry ht (by omega))
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 2 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 2 by omega)
    have hp := e.old i hi
    norm_num [M] at hp
    linarith only [e.initial,e.terminal,e.margin,hd',hp]
  · have hp := e.fine _ _ i hi hlate hc
    norm_num [Price,M,budget,Q,q,offset] at hp ⊢
    linarith only [hp]

/-- The next line has d+1 more units. Its signed offset is already
positive at date zero with room in every strip of size at least d+2. -/
theorem Ends.enter_next (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (ha : Choice K s a) (hd : 0 ≤ d) {j : ℤ} (hj : d+2 ≤ j)
    (hp : Price a Z R d) :
    Entry j n J C (K+(d+1)) (a+span (d+1)) := by
  have hl := ha.low
  have hb : s < (M:ℝ)*((d+1:ℤ):ℝ)+budget-((a+span (d+1):ℤ):ℝ) := by
    norm_num [Price,M,budget,Q,span] at hp ⊢
    linarith only [e.terminal,e.margin,hp]
  have hx : a+span (d+1) < width (d+2) := by
    have hx' : ((a+span (d+1):ℤ):ℝ) < (width (d+2):ℝ) := by
      norm_num [M,budget,span,width] at hb ⊢
      linarith only [e.initial,hb]
    exact_mod_cast hx'
  refine ⟨align_up ha.aligned _,0,Nat.zero_le _,?_,?_,e.enter _ _ hb⟩
  · norm_num [Q,span,allowance] at hl ⊢
    omega
  · rw [h.zero]
    unfold width at hx ⊢
    omega

/-- A bound at level d+1 allows a start d+2 units higher. One large
reset and the common list reach level d, improving the bound by M−q. -/
theorem Ends.descend (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (slots : Fits r k v b m) (ha : Choice K s a) (hd : 0 ≤ d) (hd' : d < r)
    (hp : Price a Z R (d+1)) : Price a Z R d := by
  have hr := end_room e.total ha
  have hu := slots.cover h.low a
  have hentry := e.enter_next h ha (by omega : 0 ≤ d+1) (by omega : d+1+2 ≤ r+2) hp
  have hdown := h.restart (by omega) le_rfl hentry (by
    unfold q at hu
    unfold span
    omega)
  have h₁ : Active n J C (K+(d-r)) (a+q*(d-r)) := by
    rw [show K+(d-r)=K+(d+1+1)-(r+2) by omega,
        show a+q*(d-r) = a+span (d+1+1)-span (r+2) by unfold span q; ring]
    exact hdown
  have h₂ := h.translate (K := K) (a := a) (j := d-r) (c := q*(d-r)) slots h₁
    (by unfold q; omega)
  rw [show K-v+r+(d-r)=K-v+d by omega,
      show offset a k+q*r+q*(d-r)=offset a k+q*d by ring] at h₂
  exact e.cost h hd'.le h₂

theorem downward {P : ℤ → Prop} (hr : 0 ≤ r) (base : P r)
    (step : ∀ d : ℤ, 0 ≤ d → d < r → P (d+1) → P d) : P 0 := by
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  clear hr
  induction t with
  | zero => exact base
  | succ t ih =>
    rw [Nat.cast_succ] at base
    exact ih (step t (by omega) (by omega) base)
      (fun d hd hd' => step d hd (by omega))

theorem Ends.baseline (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (slots : Fits r k v b m) (ha : Choice K s a) : Price a Z R 0 := by
  have hl := h.low
  have hr := end_room e.total ha
  have hu := slots.cover h.low a
  have he : ∀ c : ℤ, s < (budget:ℝ)-c → C K c 0 := by
    intro c hc
    simpa only [add_zero] using e.enter 0 c (by simpa using hc)
  have hfirst := lift_entry (h.first e.start he ha (by unfold q at hu; omega))
  have hbase : Active n J C (K-v+r) (offset a k + q*r) := by
    simpa only [add_zero] using h.translate (j := 0) (c := 0) (K := K) (a := a) slots
      (by simpa only [add_zero] using hfirst) (by unfold q; omega)
  exact downward (P := Price a Z R) (by omega) (e.cost h le_rfl hbase)
    (fun _ hd hd' => e.descend h slots ha hd hd')

/-- The upper line would be too expensive at a late contact, since
(r+1)(M−q)+R < Q. Its old-price drop gives Z < R. -/
theorem Ends.pay (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (ha : Choice K s a)
    (ht : Active n J C (K-v+r+1) (offset a k+span (r+1))) :
    Z < R := by
  have hr := h.low
  obtain ⟨i,hi,_,_,hc,hdrop|hlate⟩ := h.stop_at (d := r+2) (by omega) le_rfl
    (active_entry ht (by omega))
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 1 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 1 by omega)
    have hp := e.old i hi
    norm_num [M] at hp
    linarith only [hd',hp]
  · have hp := e.fine _ _ i hi hlate hc
    have ht' := ha.paid
    have hm : (r:ℝ) ≤ 4 := by exact_mod_cast h.high
    norm_num [M,offset,span,Q,budget] at hp ht'
    linarith only [hp,ht',hm,e.margin,e.terminal]

theorem Ends.impossible (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (slots : Fits r k v b m) : False := by
  obtain ⟨a,ha⟩ := choose_offset K e.initial
  have hr := end_room e.total ha
  have hl := h.low
  have hp := e.baseline h slots ha
  have he := e.enter_next h ha le_rfl (j := 2) (by decide) hp
  have hue : Active n J C (K+1) (a+span 1) := by
    rw [zero_add] at he
    exact he
  have ht := h.translate (j := 1) (c := span 1) (K := K) (a := a) slots hue
    (by unfold q span; omega)
  rw [show offset a k + q*r + span 1 = offset a k + span (r+1) by
    unfold q span
    ring] at ht
  have hz := e.pay h ha ht
  have hw := lower_room ha e.total e.terminal e.margin hz
  have hlast := h.restart (d := r+2) (by omega) le_rfl (active_entry ht (by omega)) (by
    unfold period period₂ at hw
    unfold span
    omega)
  rw [show K-v+r+1-(r+2)=K-v+(-1) by omega,
      show offset a k+span (r+1)-span (r+2) = offset a k+q*(-1) by
        unfold span q
        ring] at hlast
  have hneg := e.cost h (by omega : (-1:ℤ) ≤ r) hlast
  have hlow := ha.paid
  norm_num [Price,budget,Q] at hneg hlow
  linarith only [hneg,hlow,e.terminal,e.margin]

theorem Ends.step (e : Ends n J D C K k v s Z R) (h : Family r n J D C)
    (hk : k = 431166034846567*u + 483615324366283*v)
    (prev : (r+1)*u ≤ (v:ℤ)+1) : (r+2)*u ≤ (v:ℤ)+1 := by
  by_contra! hfail
  obtain ⟨b,m,slots⟩ := list_exists hk prev (by omega)
  exact e.impossible h slots

#print axioms list_exists
#print axioms Fits.cover
#print axioms Family.translate
#print axioms Ends.cost
#print axioms Ends.enter_next
#print axioms Ends.descend
#print axioms downward
#print axioms Ends.baseline
#print axioms Ends.pay
#print axioms Ends.impossible
#print axioms Ends.step
end
end Winding.History.OpenPath.Reset.Level
