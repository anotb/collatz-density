import LowerReturn
import ShiftPacking

/-!
# The two descent branches on the original integer

The 64-block test uses the 12-bit cap. Both secondary implementations
restart the original candidate. They stop successfully at the first
iteration strictly below the floor, including at the last allowed step.
-/
namespace Winding.SlopeProducts.Deadline
open Shift Finset

variable {x r k c : ℕ}

def small (x : ℕ) : Prop :=
  x/2^64 = 0 ∧ x/2^32%2^32 < 2^16

theorem small_iff (x : ℕ) : small x ↔ x < 2^48 := by
  unfold small
  omega

private theorem cap_bound (r : ℕ) : Lower.descentCap r ≤ 524288 := by
  apply Finset.sup_le_iff.mpr
  intro j hj
  have h : j ≤ 12 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact (Nat.div_le_self _ _).trans (by omega)

def capTest (x : ℕ) : Prop :=
  x/2^96 = 0 ∧ x/2^32%2^64 < Lower.descentCap (x%4096) * 2^9

theorem cap_iff (x : ℕ) :
    capTest x ↔ x < 2^41 * Lower.descentCap (x%4096) := by
  have hc := cap_bound (x%4096)
  unfold capTest
  omega

theorem jump_fits (hx : x < 2^120) : nextZ x < 2^128 := by
  have hr : x%4096 < 4096 := Nat.mod_lt _ (by decide)
  have hp := (word_bounds (x%4096) 12).1
  have hd := Lower.image_lt (show x%4096 < 2^12 from hr)
  have hm := Nat.mul_le_mul_right (x/4096) hp
  unfold nextZ
  omega

def Primary : ℕ → ℕ → Prop
  | 0, x => small x
  | k+1, x => capTest x ∨ (x < 2^120 ∧ Primary k (nextZ x%2^128))

theorem primary_iff (k x : ℕ) : Primary k x ↔ Lower.Fast k x := by
  induction k generalizing x with
  | zero => exact small_iff _
  | succ k ih =>
    rw [Primary,Lower.Fast,cap_iff]
    by_cases h : x < 2^120
    · rw [Nat.mod_eq_of_lt (jump_fits h),ih]
    simp only [h,false_and,or_false]

theorem primary_sound (h : Primary 64 x) :
    ∃ j ≤ 768, shortcut^[j] x < 2^48 :=
  Lower.fast_sound ((primary_iff 64 x).mp h)

/-- One base-2^32 limb of 3x+c. -/
abbrev radix : ℕ := 2^32

theorem word_fits (hr : r < radix) (hc : c ≤ 2) :
    3*r+c < 2^64 ∧ (3*r+c)/radix ≤ 2 := by
  unfold radix at *
  omega

def multiply (x c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,c)
  | k+1 =>
    let z := 3*(x%radix)+c
    let t := multiply (x/radix) (z/radix) k
    (z%radix + radix*t.1,t.2)

theorem multiply_exact (hx : x < radix^k) (hc : c ≤ 2) :
    let t := multiply x c k
    t.1 < radix^k ∧ t.2 ≤ 2 ∧ t.1 + radix^k*t.2 = 3*x+c := by
  induction k generalizing x c with
  | zero =>
    rw [pow_zero] at hx
    have h : x = 0 := by omega
    simp only [multiply,pow_zero,zero_lt_one,one_mul,zero_add,h,mul_zero,hc,and_self]
  | succ k ih =>
    let z := 3*(x%radix)+c
    let t := multiply (x/radix) (z/radix) k
    have hr : 0 < radix := by decide
    have hz : z/radix ≤ 2 := (word_fits (Nat.mod_lt x hr) hc).2
    have hsmall : x/radix < radix^k := by
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      rwa [← pow_succ]
    obtain ⟨ht,ht',he⟩ := ih hsmall hz
    change z%radix + radix*t.1 < radix^(k+1) ∧ t.2 ≤ 2 ∧
      z%radix + radix*t.1 + radix^(k+1)*t.2 = 3*x+c
    change t.1 + radix^k*t.2 = 3*(x/radix)+z/radix at he
    change t.1 < radix^k at ht
    rw [pow_succ']
    refine ⟨?_,ht',?_⟩
    · have hm := Nat.mod_lt z hr
      have ha := Nat.mul_le_mul_left radix ht
      rw [Nat.mul_succ] at ha
      omega
    calc
      _ = z%radix + radix*(t.1+radix^k*t.2) := by ring
      _ = z%radix + radix*(z/radix) + 3*(radix*(x/radix)) := by rw [he]; ring
      _ = 3*x+c := by
        rw [Nat.mod_add_div]
        unfold z
        have hh := Nat.mod_add_div x radix
        omega

/-- For an odd input the low value is the eight-limb result. The high
value is the carry before the final right shift. -/
def numerator (x : ℕ) : ℕ × ℕ :=
  if x%2 = 0 then (x,0) else multiply x 1 8

def shifted (x : ℕ) : ℕ :=
  (numerator x).1/2 + (numerator x).2 * 2^255

theorem shifted_exact (hx : x < 2^256) :
    shifted x = shortcut x ∧ ((numerator x).2 ≤ 1 ↔ shortcut x < 2^256) := by
  unfold shifted numerator shortcut
  split
  · dsimp only
    omega
  have h := multiply_exact (x := x) (k := 8) (c := 1) hx (by decide)
  dsimp only at h
  change (multiply x 1 8).1 < 2^256 ∧ (multiply x 1 8).2 ≤ 2 ∧
    (multiply x 1 8).1 + 2^256*(multiply x 1 8).2 = 3*x+1 at h
  omega

def Direct : ℕ → ℕ → Prop
  | 0, x => x < 2^48
  | k+1, x => x < 2^48 ∨ (x < 2^256 ∧ Direct k (shortcut x))

def Wide : ℕ → ℕ → Prop
  | 0, x => small x
  | k+1, x => small x ∨
      (x < 2^256 ∧ (numerator x).2 ≤ 1 ∧ Wide k (shifted x))

private theorem direct_fits (h : Direct k x) : x < 2^256 := by
  cases k with
  | zero => exact lt_trans h (by decide : (2:ℕ)^48 < 2^256)
  | succ k =>
    rcases h with h | ⟨h,_⟩
    · exact lt_trans h (by decide : (2:ℕ)^48 < 2^256)
    exact h

/-- The 256-bit guard rejects rather than accepting a truncated integer. -/
theorem wide_iff (k x : ℕ) : Wide k x ↔ Direct k x := by
  induction k generalizing x with
  | zero => exact small_iff _
  | succ k ih =>
    rw [Wide,Direct,small_iff,ih]
    by_cases hx : x < 2^256
    · obtain ⟨he,hg⟩ := shifted_exact hx
      rw [he,hg]
      exact ⟨fun h => h.imp_right (fun p => ⟨p.1,p.2.2⟩),
        fun h => h.imp_right (fun p => ⟨p.1,direct_fits p.2,p.2⟩)⟩
    simp only [hx,false_and,or_false]

theorem direct_sound (h : Direct k x) : ∃ j ≤ k, shortcut^[j] x < 2^48 := by
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,h⟩
  | succ k ih =>
    rcases h with h | ⟨_,h⟩
    · exact ⟨0,Nat.zero_le _,h⟩
    obtain ⟨j,hj,he⟩ := ih h
    exact ⟨j+1,Nat.succ_le_succ hj,by rwa [Function.iterate_succ_apply]⟩

/-- A successful pass starts both tests at x. -/
def Returned (x : ℕ) : Prop :=
  Primary 64 x ∨ Direct 2048 x

theorem returned_wide (x : ℕ) :
    Returned x ↔ Primary 64 x ∨ Wide 2048 x := by
  rw [Returned,wide_iff]

theorem deadline (h : Returned x) : ∃ j ≤ 2048, shortcut^[j] x < 2^48 := by
  rcases h with h | h
  · obtain ⟨j,hj,he⟩ := primary_sound h
    exact ⟨j,by omega,he⟩
  exact direct_sound h

#print axioms small_iff
#print axioms cap_iff
#print axioms jump_fits
#print axioms primary_iff
#print axioms primary_sound
#print axioms word_fits
#print axioms multiply_exact
#print axioms shifted_exact
#print axioms wide_iff
#print axioms direct_sound
#print axioms returned_wide
#print axioms deadline
end Winding.SlopeProducts.Deadline
