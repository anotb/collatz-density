import LowerTable

/-!
# Integer certificates for the forward and inverse lookup tables

The lookups may retain extra candidates. We verify only the inequalities
needed to ensure that a true bounded cycle can never be lost.
-/

namespace Winding.Lower
open Shift

abbrev Costs := ℕ → ℕ → ℕ

/-- A bound for a residue only needs to be no larger than the cost of
each possible transition. The cap makes omitted exponents harmless. -/
def CostsValid (C : Costs) : Prop :=
  (∀ z < 3, C 0 z = 0) ∧
  ∀ n < 12,
    (∀ z < 3 ^ (n + 2), C (n+1) z ≤ 2 ^ (4 * (n+1))) ∧
    ∀ w < 3 ^ (n+1), w % 3 ≠ 0 →
    ∀ e : ℕ, 1 ≤ e → e ≤ 4 * (n+1) → 2 ^ e * 3 ^ n ≤ 2 ^ (4 * (n+1)) →
    ∀ z < 3 ^ (n+2), 2 ^ e * z ≡ 3 * w + 1 [MOD 3 ^ (n+2)] →
    C (n+1) z ≤ 2 ^ e * max (3 ^ n) (C n w)

private theorem past_unit {d n i s z : ℕ} (h : Past d n i s z) : z % 3 ≠ 0 := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem past_cost {C : Costs} (hc : CostsValid C)
    {d n i s z : ℕ} (h : Past d n i s z) (hz : z < 3 ^ (n + 1)) (hi : n + i = 12) :
    2 ^ s * C n z ≤ 2 ^ (d + 2) * 3 ^ 11 := by
  induction n generalizing i s z with
  | zero => rw [hc.1 z hz, mul_zero]; exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨_, e, he, _, hb, w, hw, hm, hp⟩ := h
    obtain ⟨cap, step⟩ := hc.2 n (by omega)
    have hc' : C (n+1) z ≤ 2 ^ e * max (3 ^ n) (C n w) := by
      by_cases hlim : 2 ^ e * 3 ^ n ≤ 2 ^ (4 * (n + 1))
      · have he' : e ≤ 4 * (n+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ n)).trans hlim)
        exact step w hw (past_unit hp) e he he' hlim z hz hm
      · exact (cap z hz).trans ((le_of_not_ge hlim).trans
          (Nat.mul_le_mul_left _ (le_max_left _ _)))
    have h₁ : 2 ^ (s+e) * 3 ^ n ≤ 2 ^ (d+2) * 3 ^ 11 := by
      refine (Nat.mul_le_mul_right _ hb).trans ?_
      rw [mul_assoc, ← pow_add, show i + n = 11 by omega]
    have h₂ := ih hp hw (by omega)
    refine (Nat.mul_le_mul_left (2 ^ s) hc').trans ?_
    rw [← mul_assoc, ← pow_add]
    rcases le_total (3 ^ n) (C n w) with hmax | hmax
    · rw [max_eq_right hmax]
      exact h₂
    · rw [max_eq_left hmax]
      exact h₁

def lane (d : ℕ) : ℕ := if d = 0 then 0 else if d = 1 then 7 else
  if d = 2 then 12 else if d = 3 then 15 else 13 + d
def bitAt (w i : ℕ) : Prop := w / 2 ^ i % 2 = 1

/-- The first 17 flags are relative to the pre-subtraction residue.
The high byte stores the least depth needed at the candidate itself. -/
def BackPass (T : ℕ → ℕ) (d e y : ℕ) : Prop :=
  if d < 4 then bitAt (T ((y + e) % 3 ^ 13)) (lane d + e)
  else T (y % 3 ^ 13) / 2 ^ 24 ≤ d

def BackValid (C : Costs) (T : ℕ → ℕ) : Prop :=
  ∀ y < 3 ^ 13, ∀ d < 15, (2 * y + 1) % 3 ≠ 0 →
    C 12 ((2 * y + 1) % 3 ^ 13) ≤ 2 ^ (d + 2) * 3 ^ 11 →
      ∀ e < slots d, BackPass T d e y

theorem back_pass {C : Costs} {T : ℕ → ℕ} (hc : CostsValid C) (ht : BackValid C T)
    {d e y : ℕ} (hd : d < 15) (he : e < slots d) (hu : (2 * y + 1) % 3 ≠ 0)
    (hp : Past d 12 0 0 ((2 * y + 1) % 3 ^ 13)) : BackPass T d e y := by
  have hmod : 2 * (y % 3 ^ 13) + 1 ≡ 2 * y + 1 [MOD 3 ^ 13] :=
    ((Nat.mod_modEq y _).mul_left 2).add_right 1
  have h₃ := Nat.ModEq.of_dvd (by decide : 3 ∣ (3 : ℕ) ^ 13) hmod
  have hv : (2 * (y % 3 ^ 13) + 1) % 3 ≠ 0 := h₃.symm ▸ hu
  have hbound := past_cost hc hp (Nat.mod_lt _ (by positivity)) rfl
  rw [pow_zero, one_mul] at hbound
  have hcost : C 12 ((2 * (y % 3 ^ 13) + 1) % 3 ^ 13) ≤ 2 ^ (d+2) * 3 ^ 11 := by
    rw [show (2 * (y % 3 ^ 13) + 1) % 3 ^ 13 = (2 * y + 1) % 3 ^ 13 from hmod]
    exact hbound
  have pass := ht _ (Nat.mod_lt _ (by positivity)) d hd hv hcost e he
  simpa only [BackPass, Nat.mod_add_mod, Nat.mod_mod] using pass

/-- The first byte may be too large, but must dominate a clipped minimum.
The peak byte may be too small, but must have a witnessing odd date
whenever it is positive. -/
def FrontValid (T : ℕ → ℕ) : Prop :=
  ∀ r < 2 ^ 15, let z := 2*r+1
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ 64 * (coeff z j + offset z j) + 128 * coeff z j <
      (T r % 256 + 1) * coeff z j + 64 * 2 ^ j) ∧
    (T r / 256 = 0 ∨ ∃ j < 16, shortcut^[j] z % 2 = 1 ∧
      2 ^ (j + 1 + T r / 256) < coeff z (j+1))

def FrontPass (T : ℕ → ℕ) (d y f : ℕ) : Prop :=
  let entry := T (y % 2 ^ 15)
  f + 128 ≤ entry % 256 + permit d ∧ (d < 15 → entry / 256 ≤ d)

theorem front_pass {T : ℕ → ℕ} (ht : FrontValid T)
    {d f y : ℕ} (hfront : Front d f (head y)) (hpeak : d < 15 → Peak d (head y)) :
    FrontPass T d y f := by
  let r := y % 2 ^ 15
  obtain ⟨⟨j, hj, hj', hcost⟩, hw⟩ := ht r (Nat.mod_lt _ (by positivity))
  constructor
  · rcases hfront j hj hj' with h | h
    · exact h.trans (Nat.le_add_left _ _)
    · by_contra! hbad
      change T r % 256 + permit d < f + 128 at hbad
      have hmul := Nat.mul_le_mul_right (coeff (head y) j) hbad
      change 64 * (coeff (head y) j + offset (head y) j) + 128 * coeff (head y) j <
        (T r % 256 + 1) * coeff (head y) j + 64 * 2 ^ j at hcost
      change f * coeff (head y) j + 64 * 2 ^ j ≤
        64 * (coeff (head y) j + offset (head y) j) + permit d * coeff (head y) j at h
      rw [Nat.succ_mul] at hmul
      linarith only [hcost, hmul, h]
  · intro hd
    change T r / 256 ≤ d
    rcases hw with h | ⟨i, hi, ho, hlo⟩
    · exact h.le.trans (Nat.zero_le _)
    · by_contra! hbad
      have h := hpeak hd i hi ho
      exact hlo.not_ge (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms past_cost
#print axioms back_pass
#print axioms front_pass
end Winding.Lower
