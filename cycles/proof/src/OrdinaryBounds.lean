import ShiftScan
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Ordinary periodic inputs

An ordinary return may start at an even point and may traverse the least
cycle multiple times. We preserve the supplied return length and place
the peak inside that very traversal, measured from the supplied start.
-/

namespace Winding.Ordinary
open Finset

variable {z n : ℕ}

/-- Strip precisely the even part of an ordinary orbit. -/
private theorem strip (u : ℕ) (hu : 0 < u) :
    ∃ d : ℕ, ordinary^[d] u % 2 = 1 ∧ 2 ^ d * ordinary^[d] u = u ∧
      ∀ j < d, ordinary^[j] u % 2 = 0 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u % 2 = 0
    · obtain ⟨d, ho, hh, hs⟩ := ih (u / 2) (by omega) (by omega)
      have ht : ordinary u = u / 2 := by rw [ordinary, ite_eq_left he]
      refine ⟨d + 1, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, ht, ho]
      · rw [Function.iterate_succ_apply, ht, pow_succ', mul_assoc, hh]
        omega
      · rintro (_ | j) hj
        · exact he
        · rw [Function.iterate_succ_apply, ht]
          exact hs j (by omega)
    · exact ⟨0, by simpa using (show u % 2 = 1 by omega), by simp, by simp⟩

private noncomputable def gap (u : ℕ) : ℕ := (strip (3 * u + 1) (by omega)).choose

private theorem gap_spec {u : ℕ} (hu : u % 2 = 1) :
    ordinary^[gap u + 1] u % 2 = 1 ∧ 2 ^ gap u * ordinary^[gap u + 1] u = 3 * u + 1 ∧
      ∀ j < gap u, ordinary^[j + 1] u % 2 = 0 := by
  have he : ordinary u = 3 * u + 1 := by rw [ordinary, hu, ite_eq_right (by decide)]
  simp only [Function.iterate_succ_apply, he]
  exact (strip (3 * u + 1) (by omega)).choose_spec

/-- Ordinary times of the successive odd departures, starting from an odd u. -/
private noncomputable def date (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => gap (ordinary^[date u i] u) + 1 + date u i

private theorem date_odd {u : ℕ} (hu : u % 2 = 1) (i : ℕ) :
    ordinary^[date u i] u % 2 = 1 := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [date, Function.iterate_add_apply]
    exact (gap_spec ih).1

private theorem bracket (u t : ℕ) : ∃ i, date u i ≤ t ∧ t < date u (i + 1) := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp [date]⟩
  | succ t ih =>
    obtain ⟨i, hl, hr⟩ := ih
    by_cases h : t + 1 < date u (i + 1)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i + 1, by omega, by rw [date]; omega⟩

private theorem hit {u : ℕ} (ho : u % 2 = 1) (h : ordinary^[n] u = u) :
    ∃ k, date u k = n := by
  obtain ⟨k, hl, hr⟩ := bracket u n
  refine ⟨k, ?_⟩
  by_contra hne
  rw [date] at hr
  have ht := (gap_spec (date_odd ho k)).2.2 (n - date u k - 1) (by omega)
  rw [← Function.iterate_add_apply,
    show n - date u k - 1 + 1 + date u k = n by omega, h, ho] at ht
  omega

/-- Count odd inputs in the original ordinary traversal. -/
def oddVisits (z n : ℕ) : ℕ := ∑ i ∈ range n, ordinary^[i] z % 2

private theorem visit_add (u s t : ℕ) :
    oddVisits u (s + t) = oddVisits u s + oddVisits (ordinary^[s] u) t := by
  unfold oddVisits
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm s i, Function.iterate_add_apply]

private theorem visits {u : ℕ} (ho : u % 2 = 1) (i : ℕ) :
    oddVisits u (date u i) = i := by
  induction i with
  | zero => simp [oddVisits, date]
  | succ i ih =>
    have hd := date_odd ho i
    have he : oddVisits (ordinary (ordinary^[date u i] u)) (gap (ordinary^[date u i] u)) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact (gap_spec hd).2.2 j (mem_range.mp hj)
    have h₁ : oddVisits (ordinary^[date u i] u) 1 = 1 := by simp [oddVisits, hd]
    rw [date, Nat.add_comm _ (date u i), visit_add, ih, Nat.add_comm _ 1,
      visit_add, h₁, Function.iterate_one, he, add_zero]

private theorem from_one (j : ℕ) :
    ordinary^[j] 1 = 1 ∨ ordinary^[j] 1 = 2 ∨ ordinary^[j] 1 = 4 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- Extract a closed odd path with exactly the original count and ordinary length. -/
theorem traversal (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ (k : ℕ) (x a : ℕ → ℕ), Cycle k x a ∧ (∀ i < k, x i % 2 = 1) ∧
      (∃ i < k, 1 < x i) ∧ oddVisits z n = k ∧ k + clock k a = n ∧
      ∀ j : ℕ, ∃ t < n, ordinary^[t] z = ordinary^[j] (x 0) := by
  have hper : Function.IsPeriodicPt ordinary n z := hr
  obtain ⟨d, hd, _, _⟩ := strip z hz
  let u := ordinary^[d] z
  have hr' : ordinary^[n] u = u := (hper.apply_iterate d).eq
  have hlu : 1 < u := by
    by_contra! h
    have ho : u % 2 = 1 := hd
    have hu : u = 1 := by omega
    have he : ordinary^[n - d % n] 1 = z := by
      rw [← hu]
      unfold u
      rw [← hper.iterate_mod_apply d, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt d hn).le, hr]
    have ht := from_one (n - d % n)
    rw [he] at ht
    omega
  obtain ⟨k, hk⟩ := hit hd hr'
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, date] at hk
    omega
  let x := fun i => ordinary^[date u i] u
  let a := fun i => gap (x i)
  have ho : ∀ i, x i % 2 = 1 := date_odd hd
  have ht : ∀ i, i + clock i a = date u i := by
    intro i
    induction i with
    | zero => simp [clock, date]
    | succ i ih =>
      have hc : clock (i + 1) a = clock i a + gap (x i) := sum_range_succ a i
      rw [hc, date]
      change i + 1 + (clock i a + gap (x i)) = gap (x i) + 1 + date u i
      omega
  refine ⟨k, x, a, ?_, fun i _ => ho i, ⟨0, hk', hlu⟩, ?_, (ht k).trans hk, ?_⟩
  · refine ⟨hk', ?_, ?_, ?_⟩
    · change ordinary^[date u k] u = u
      rw [hk, hr']
    · intro i _
      have := ho i
      omega
    · intro i _
      unfold a x
      rw [date, Function.iterate_add_apply]
      exact (gap_spec (ho i)).2.1
  · have h₁ := visit_add z d n
    rw [Nat.add_comm d n, visit_add z n d, hr] at h₁
    have h₂ : oddVisits u n = k := by rw [← hk]; exact visits hd k
    change oddVisits z n + oddVisits z d = oddVisits z d + oddVisits u n at h₁
    omega
  · intro j
    refine ⟨(j + d) % n, Nat.mod_lt _ hn, ?_⟩
    rw [hper.iterate_mod_apply, Function.iterate_add_apply]
    rfl

/-- Each residue may have its own front length, block count and certified
mantissa. In particular disjoint intervals may use different devices. -/
def MixedScan (B q : ℕ) : Prop :=
  ∀ r : ℕ, r < q → ∃ L N u : ℕ,
    12 ≤ L ∧ L ≤ 24 ∧ 2 ≤ N ∧ N ≤ 10 ∧ Shift.Mantissa q r u ∧
    ∀ b : ℕ, 47 ≤ b → b < B → Shift.Pass (Shift.sample u b) L N →
      ∃ t : ℕ, shortcut^[t] (Shift.decode (Shift.sample u b)) < 2 ^ 48

theorem uniform_to_mixed {B q : ℕ} (hs : Shift.Scanned B q) : MixedScan B q := by
  obtain ⟨L, N, hl, hL, hn, hN, hc⟩ := hs
  intro r hr
  obtain ⟨u, hu, h⟩ := hc r hr
  exact ⟨L, N, u, hl, hL, hn, hN, hu, h⟩

/-- Every permitted profile examines at most 120 virtual prefixes. -/
theorem mixed_grid {B q : ℕ} (hq : 0 < q) (hB : B ≤ 98) (hs : MixedScan B q) :
    Shift.GridCheck B q 120 := by
  intro b hf hb r hr hrq w he
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  obtain ⟨L, N, u, hl, hL, _, hN, hm, h⟩ := hs r (by exact_mod_cast hrq)
  obtain ⟨hw, hp⟩ := Shift.pass_of_eligible he (Shift.point_encloses hq hm (by omega))
    (L := L) (by omega) (by omega) hN (by omega)
  rw [← Shift.sample_eq u (by omega)] at hw hp
  rw [← hw]
  exact h b hf hb hp

/-- The output counts refer to the given return, without a minimality assumption. -/
structure Bounds (z n periodFloor peakFloor oddFloor halvingFloor : ℕ) : Prop where
  period : periodFloor ≤ n
  peak : ∃ t < n, peakFloor < ordinary^[t] z
  odd : oddFloor ≤ oddVisits z n
  halvings : halvingFloor ≤ n - oddVisits z n

private theorem transfer {P H Q A : ℕ}
    (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (h : ∀ {k : ℕ} {x a : ℕ → ℕ}, Cycle k x a → (∀ i < k, x i % 2 = 1) →
      (∃ i < k, 1 < x i) → Q ≤ k ∧ A ≤ clock k a ∧ P ≤ k + clock k a ∧
      ∃ j < k + clock k a, H < ordinary^[j] (x 0)) : Bounds z n P H Q A := by
  obtain ⟨k, x, a, C, ho, hnt, hodd, he, image⟩ := traversal hz hn hr hne
  obtain ⟨hk, ha, hp, j, _, hj⟩ := h C ho hnt
  obtain ⟨t, ht, ht'⟩ := image j
  exact ⟨by omega, ⟨t, ht, by rw [ht']; exact hj⟩, by omega, by omega⟩

theorem standard79 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 79 890638885193) :
    Bounds z n 2302268119908 (2 ^ 80) 890638885193 1411629234715 := by
  apply transfer hz hn hr hne
  intro k x a C ho hnt
  obtain ⟨hk, ha, hp, _⟩ := period79 C ho hnt hsmall hgrid
  exact ⟨hk, ha, hp, peak80 C ho hnt hsmall hgrid⟩

theorem standard88 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 88 11571718688839) :
    Bounds z n 29912458879543 (2 ^ 90) 11571718688839 18340740190704 := by
  apply transfer hz hn hr hne
  intro k x a C ho hnt
  obtain ⟨hk, ha, hp, _⟩ := period88 C ho hnt hsmall hgrid
  exact ⟨hk, ha, hp, peak90 C ho hnt hsmall hgrid⟩

theorem shifted91 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hsmall : SmallDescent 48)
    (hscan : MixedScan 91 64021008208555) :
    Bounds z n 165491905477476 (2 ^ 92) 64021008208555 101470897268921 := by
  apply transfer hz hn hr hne
  intro k x a C ho hnt
  obtain ⟨hk, ha, hp, _, hpeak⟩ := Shift.period91 C ho hnt hsmall
    (mixed_grid (by decide) (by decide) hscan)
  exact ⟨hk, ha, hp, hpeak⟩

theorem shifted97 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hsmall : SmallDescent 48)
    (hscan : MixedScan 97 431166034846567) :
    Bounds z n 1114548031663007 (2 ^ 98) 431166034846567 683381996816440 := by
  apply transfer hz hn hr hne
  intro k x a C ho hnt
  obtain ⟨hk, ha, hp, _, hpeak⟩ := Shift.period97 C ho hnt hsmall
    (mixed_grid (by decide) (by decide) hscan)
  exact ⟨hk, ha, hp, hpeak⟩

theorem shifted98 (hz : 0 < z) (hn : 0 < n) (hr : ordinary^[n] z = z)
    (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) (hsmall : SmallDescent 48)
    (hscan : MixedScan 98 914781359212850) :
    Bounds z n 2364675509923947 (2 ^ 99) 914781359212850 1449894150711097 := by
  apply transfer hz hn hr hne
  intro k x a C ho hnt
  obtain ⟨hk, ha, hp, _, hpeak⟩ := Shift.period98 C ho hnt hsmall
    (mixed_grid (by decide) (by decide) hscan)
  exact ⟨hk, ha, hp, hpeak⟩

#print axioms traversal
#print axioms uniform_to_mixed
#print axioms mixed_grid
#print axioms standard79
#print axioms standard88
#print axioms shifted91
#print axioms shifted97
#print axioms shifted98
end Winding.Ordinary
