module

public import Proof.LeadSwitch
public import Proof.CycleBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Reduction from the finite return checks to the cycle length bounds -/

@[expose] public section

namespace Collatz
open Winding Winding.Shift Winding.History Winding.Slope
open Winding.Slope.Bounded.Eight (RowsFrom cycle_rate_from)

/-- The low byte lies in the crossing window and the first eight steps allow a crossing. -/
def window (m : ℕ) : Prop :=
  96 ≤ m % 256 ∧ m % 256 ≤ 149 ∧ 0 < firstTable (4 * (m / 256 % 64) + 3) 8

/-- An accepted number must visit a value below 2^48 in at most 2048 shortcuts. -/
def returns (m : ℕ) : Prop := ∃ j ≤ 2048, shortcut^[j] (decode m) < 2^48

/-- Batch A. The first part tests 20 initial steps and five blocks.
The remainder uses the 16-step history table F and ten blocks. -/
def baseGrid (F : Table) : Prop :=
  ∀ r < 431166034846567, ∃ u < 2^128, Mantissa 431166034846567 r u ∧
    ∀ b, 47 ≤ b → b < 97 →
      let m := sample u b
      window m → decode m % 3 ≠ 0 →
      (if r < 95107755802624 then
        digit m < firstTable (4 * address m 20 + 3) 20 ∧
        DeviceKeep 3072 (decode m) (initial (digit m)) 5
      else digit m < F (address m 16) ∧
        DeviceKeep 3072 (decode m) (initial (digit m)) 10) → returns m

/-- A moving grid. The row r fixes a residue modulo q. The same rounded
value u must work at all scales b in the half-open interval [lo,hi). -/
def movingGrid (F T : Table) (start stop lo hi : ℕ) (p q c : ℤ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop →
    ∃ u < 2^128, Mantissa q.toNat ((c + p*((r:ℤ) - 16)) % q).toNat u ∧
      ∀ b, lo ≤ b → b < hi →
        let m := sample u b
        window m → decode m % 3 ≠ 0 → digit m < F (address m 16) →
        LocalKeep T (decode m) (initial (digit m)) 10 → returns m

/-- The external finite computations in the paper. The three grids correspond
to A, B through E and F through G. Both threshold tables need local witnesses.
Only their first 16384 and 4096 entries respectively are used. -/
def ReturnChecks : Prop :=
  ∃ F T : Table, Valid 16 F ∧ LocalValid T ∧ baseGrid F ∧
    movingGrid F T 0 2200000005500016 47 101
      (550000000000000 * 683381996816440 - 1)
      (550000000000000 * 431166034846567) 550000005500000 ∧
    movingGrid F T 2200000005500000 4300088629776711 63 104
      355843536792578423977756159879 224512274978537352817333118609 655121731099206

open Finset

private theorem states (x n : ℕ) : Collatz.after x n = ordinary^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Collatz.after, ih, Function.iterate_succ_apply]
    rfl

private theorem visits (x n : ℕ) : Collatz.oddSteps x n = Ordinary.oddVisits x n := by
  induction n generalizing x with
  | zero => simp [Collatz.oddSteps, Ordinary.oddVisits]
  | succ n ih =>
    have hs : Collatz.step x = ordinary x := rfl
    rw [Collatz.oddSteps, ih, hs]
    have hh : Ordinary.oddVisits x (n+1) = Ordinary.oddVisits (ordinary x) n + x%2 := by
      simp only [Ordinary.oddVisits, Finset.sum_range_succ', Function.iterate_succ_apply,
        Function.iterate_zero_apply]
    rw [hh]
    split <;> omega

private theorem inWindow {m : ℕ}
    (ha : mask15 (m % 256) = true) (hb : keep8 (m / 256 % 64) = true) : window m := by
  have d := (mask15_table ⟨m % 256,Nat.mod_lt _ (by decide)⟩).mp ha
  have e := (keep8_table ⟨m / 256 % 64,Nat.mod_lt _ (by decide)⟩).mp hb
  exact ⟨d.1,d.2,e⟩

private theorem clear {m : ℕ} (h : returns m) : Cleared m := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,hj.trans (by decide),he⟩

private theorem mixed {F : Table} (g : baseGrid F) :
    Mixed 97 431166034846567 F := by
  intro r hr
  obtain ⟨u,hu,hm,hrow⟩ := g r hr
  refine ⟨u,hu,hm,?_⟩
  intro b hl hh
  by_cases h : r < 95107755802624
  · refine Or.inl ⟨20,5,by decide,by decide,by decide,by decide,?_⟩
    rintro ⟨ha,hb,h₁,h₂,h₃⟩
    apply clear
    apply hrow b hl hh (inWindow ha hb) h₂
    rw [ite_eq_left h]
    exact ⟨h₁,h₃⟩
  · refine Or.inr ⟨10,by decide,by decide,?_⟩
    rintro ⟨ha,hb,h₁,h₂,h₃⟩
    apply clear
    apply hrow b hl hh (inWindow ha hb) h₂
    rw [ite_eq_right h]
    exact ⟨h₁,h₃⟩

private theorem localCell {m : ℕ} {F T : Table} (h :
    window m → decode m % 3 ≠ 0 → digit m < F (address m 16) →
    LocalKeep T (decode m) (initial (digit m)) 10 → returns m) : LocalCell F T m := by
  refine ⟨10,by decide,le_rfl,?_⟩
  rintro ⟨ha,hb,h₁,h₂,h₃⟩
  exact clear (h (inWindow ha hb) h₂ h₁ h₃)

variable {x n : ℕ}

/-- A nontrivial circuit has at most P/Q halvings per odd step. -/
theorem halving_bound (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    (n - oddSteps x n) * 4300088629776831 ≤ oddSteps x n * 6815479227973696 := by
  obtain ⟨F,T,hf,ht,ha,hb,hc⟩ := tests
  obtain ⟨floor48,cond⟩ := Slope.Bounded.Eight.of_descent small
  have first : Slope.Bounded.Rows F T 2200000005500016 := by
    intro r hr
    obtain ⟨u,hu,hm,hw⟩ := hb r (Nat.zero_le _) hr
    exact ⟨u,hu,hm,fun b hl hh => .inr (.inr (localCell (hw b hl hh)))⟩
  have last : RowsFrom 2200000005500000 F T := by
    intro r hl hh
    obtain ⟨u,hu,hm,hw⟩ := hc r hl hh
    exact ⟨u,hu,hm,fun b h₁ h₂ => localCell (hw b h₁ h₂)⟩
  have data : Slope.Bounded.Data F T 2200000005500016 := ⟨floor48,hf,mixed ha,ht,first⟩
  rw [states] at closed
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hx hn closed other
  have h := cycle_rate_from data (by decide : 2200000005500000 + 16 ≤ 2200000005500016)
    (by decide) last cond C ho hnt
  rw [visits,hodd,← he,Nat.add_sub_cancel_left]
  norm_num [Slope.Bounded.Eight.period,Slope.Bounded.Eight.steps] at h
  exact_mod_cast h

/-- Ordinary steps count the odd operation and its first halving separately. -/
theorem cycle_length (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    4300088629776831 ≤ oddSteps x n ∧
    6815479227973696 ≤ n - oddSteps x n ∧
    11115567857750527 ≤ n :=
  period hn closed (halving_bound small tests hx hn closed other)

set_option maxHeartbeats 900000 in
/-- The two integer coordinates constrain both counts, even for long returns.
The second comparison is the rational (P + 4p) / (Q + 4q) below log₂ 3. -/
theorem count_coordinates (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    ∃ u v : ℕ, 1 ≤ u ∧ v < 4 * u ∧
      oddSteps x n = 4300088629776831 * u + 483615324366283 * v ∧
      n - oddSteps x n = 6815479227973696 * u + 766512153894657 * v := by
  have upper := halving_bound small tests hx hn closed other
  rw [states] at closed
  obtain ⟨k,w,a,C,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  have lo := lower_rate (p := 9881527843552324) (q := 6234549927241963) C (by decide)
    (show (9881527843552324 : ℝ) * Real.log 2 ≤ 6234549927241963 * Real.log 3 by
      linarith only [hu₂,hl₃])
  rw [visits, ho, ← he, Nat.add_sub_cancel_left] at upper ⊢
  have h₁ : k * 766512153894657 < clock k a * 483615324366283 := by omega
  refine ⟨clock k a * 483615324366283 - k * 766512153894657,
    k * 6815479227973696 - clock k a * 4300088629776831, ?_⟩
  omega

/-- There are only four possible count pairs below twice the lower bound.
No existence claim is made for any of the four pairs. -/
theorem first_four (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (short : n < 2 * 11115567857750527) :
    ∃ v : ℕ, v < 4 ∧ oddSteps x n = 4300088629776831 + 483615324366283 * v ∧
      n = 11115567857750527 + 1250127478260940 * v := by
  obtain ⟨u,v,hu,hv,hk,hh⟩ := count_coordinates small tests hx hn closed other
  have le : oddSteps x n ≤ n := by
    rw [states] at closed
    obtain ⟨k,_,_,_,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
    rw [visits, ho, ← he]
    exact Nat.le_add_right _ _
  have total : n = 11115567857750527 * u + 1250127478260940 * v := by
    calc
      n = oddSteps x n + (n - oddSteps x n) := (Nat.add_sub_of_le le).symm
      _ = _ := by rw [hh, hk]; ring
  have hu₁ : u = 1 := by
    by_contra hne
    have h₂ : 2 ≤ u := by omega
    apply (Nat.not_le_of_lt short)
    rw [total, Nat.mul_comm 2]
    exact (Nat.mul_le_mul_left _ h₂).trans (Nat.le_add_right _ _)
  subst u
  exact ⟨v, hv, by simpa only [Nat.mul_one] using hk,
    by simpa only [Nat.mul_one] using total⟩

end Collatz

namespace Collatz.Candidates

def rows : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range 18).sigma fun u => Finset.range (min (4*u) (9*(18-u)))

def steps (a : Σ _ : ℕ, ℕ) : ℕ :=
  11115567857750527 * a.1 + 1250127478260940 * a.2

def lengths : Finset ℕ := rows.image steps

private theorem in_range {u v : ℕ}
    (h : 11115567857750527*u + 1250127478260940*v ≤ 200000000000000000) :
    u < 18 ∧ v < 9*(18-u) := by
  have hu : u < 18 := by linarith
  have h' : u ≤ 17 := by omega
  have ht : v + 9*u < 162 := by linarith only [h,h']
  omega

/-- Multiplication by q recovers the row index modulo S. -/
private theorem index {N S q Q a b : ℕ} (det : q*N = 1 + S*Q) (h : a < S) :
    q*(N*a + S*b) % S = a := by
  rw [show q*(N*a + S*b) = a + S*(Q*a+q*b) by
    rw [Nat.mul_add, ← Nat.mul_assoc, det]
    ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private theorem inject {N S q Q a b i j : ℕ} (det : q*N = 1 + S*Q)
    (ha : a < S) (hi : i < S) (eq : N*a + S*b = N*i + S*j) :
    a = i ∧ b = j := by
  have e := congrArg (fun x : ℕ => q*x % S) eq
  change q*(N*a + S*b) % S = q*(N*i + S*j) % S at e
  rw [index det ha, index det hi] at e
  subst i
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_le a |>.trans_lt ha)
    (Nat.add_left_cancel eq)⟩

private theorem distinct : Set.InjOn steps rows := by
  rintro ⟨u,v⟩ hx ⟨i,j⟩ hy e
  have hu : u < 18 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  have hi : i < 18 := Finset.mem_range.mp (Finset.mem_sigma.mp hy).1
  have hb : 18 ≤ 1250127478260940 := by decide
  have det : (483615324366283:ℕ)*11115567857750527 =
      1 + 1250127478260940*4300088629776831 := by decide
  obtain ⟨rfl,rfl⟩ := inject (b := v) (j := j) det (hu.trans_le hb) (hi.trans_le hb) e
  rfl

/-- This counts distinct possible lengths, not cycles. -/
theorem card : lengths.card = 447 := by
  rw [lengths, Finset.card_image_of_injOn distinct, rows, Finset.card_sigma]
  simp only [Finset.card_range]
  norm_num [Finset.sum_range_succ]

open Winding Winding.Shift

/-- Every nontrivial positive return in the stated window belongs to the list. -/
theorem membership {x n : ℕ} (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (cap : n ≤ 200000000000000000) :
    n ∈ lengths := by
  obtain ⟨u,v,_,hv,hk,hh⟩ := count_coordinates small tests hx hn closed other
  have le : oddSteps x n ≤ n := by
    rw [states] at closed
    obtain ⟨k,_,_,_,_,_,ho,he,_⟩ := Ordinary.traversal hx hn closed other
    rw [visits, ho, ← he]
    exact Nat.le_add_right _ _
  have total : n = 11115567857750527 * u + 1250127478260940 * v := by
    calc
      n = oddSteps x n + (n - oddSteps x n) := (Nat.add_sub_of_le le).symm
      _ = _ := by rw [hh,hk]; ring
  rw [total] at cap
  obtain ⟨hu,hl⟩ := in_range cap
  exact Finset.mem_image.mpr ⟨⟨u,v⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr (lt_min hv hl)⟩, total.symm⟩

end Collatz.Candidates
