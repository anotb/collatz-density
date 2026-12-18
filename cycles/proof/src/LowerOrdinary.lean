import LowerCycle

/-!
# From an ordinary positive return to a closed odd traversal

This step imposes no primality, minimality, distinctness, parity, or
indexing hypothesis on the ordinary period.
-/

namespace Winding.Lower
open Finset

/-- Remove all initial halvings in a closed positive set. -/
private theorem strip_even (S : ℕ → Prop)
    (closed : ∀ u, S u → S (ordinary u)) (positive : ∀ u, S u → 0 < u) :
    ∀ u, S u → ∃ v d : ℕ, S v ∧ v % 2 = 1 ∧ 2 ^ d * v = u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    by_cases hev : u % 2 = 0
    · have hp := positive u hu
      have hhalf : S (u / 2) := by
        simpa only [ordinary, ite_eq_left hev] using closed u hu
      obtain ⟨v, d, hv, ho, he⟩ := ih (u / 2) (by omega) hhalf
      refine ⟨v, d + 1, hv, ho, ?_⟩
      rw [pow_succ', mul_assoc, he]
      omega
    · exact ⟨u, 0, hu, by omega, by simp⟩

/-- Every nonempty bounded forward-closed set of integers greater than one
contains an odd traversal. Its intervening ordinary values stay in the set. -/
theorem odd_traversal (S : ℕ → Prop) (hne : ∃ u, S u)
    (closed : ∀ u, S u → S (ordinary u)) (large : ∀ u, S u → 1 < u)
    {H : ℕ} (bounded : ∀ u, S u → u ≤ H) :
    ∃ (k : ℕ) (x a : ℕ → ℕ), Cycle k x a ∧ (∀ i < k, x i % 2 = 1) ∧
      (∀ i < k, 1 < x i) ∧ ∀ i < k, S (3 * x i + 1) := by
  have cut := strip_even S closed (fun u hu => (by decide : 0 < 1).trans (large u hu))
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, _, hv, hov, _⟩ := cut u hu
  let A := {w : ℕ // S w ∧ w % 2 = 1}
  have post (a : A) : S (3 * a.val + 1) := by
    simpa only [ordinary, a.property.2, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      using closed a.val a.property.1
  have step (a : A) : ∃ p : A × ℕ, 2 ^ p.2 * p.1.val = 3 * a.val + 1 := by
    obtain ⟨w, d, hw, ho, he⟩ := cut _ (post a)
    exact ⟨(⟨w, hw, ho⟩, d), he⟩
  let next : A → A := fun a => (step a).choose.1
  let seq : ℕ → A := fun t => next^[t] ⟨v, hv, hov⟩
  let f : ℕ → ℕ := fun t => (seq t).val
  let g : ℕ → ℕ := fun t => (step (seq t)).choose.2
  have path (t : ℕ) : 2 ^ g t * f (t + 1) = 3 * f t + 1 := by
    have he : seq (t + 1) = next (seq t) := Function.iterate_succ_apply' _ _ _
    unfold f
    rw [he]
    exact (step (seq t)).choose_spec
  have hmap : Set.MapsTo f (range (H + 2)) (range (H + 1)) := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded _ (seq i).property.1))
  obtain ⟨l, _, m, _, hne', he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (H + 2)) (t := range (H + 1)) (by simp) hmap
  obtain ⟨s, t, hst, hsame⟩ : ∃ s t : ℕ, s < t ∧ f t = f s := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨l, m, h, he.symm⟩
    · exact ⟨m, l, h, he⟩
  refine ⟨t - s, fun i => f (s + i), fun i => g (s + i), ?_, ?_, ?_, ?_⟩
  · exact ⟨by omega, by rw [Nat.add_sub_of_le hst.le, Nat.add_zero, hsame],
      fun i _ => (by decide : 0 < 1).trans (large _ (seq (s+i)).property.1),
      fun i _ => path (s + i)⟩
  · exact fun i _ => (seq (s+i)).property.2
  · exact fun i _ => large _ (seq (s+i)).property.1
  · exact fun i _ => post (seq (s+i))

private theorem from_one (n : ℕ) :
    ordinary^[n] 1 = 1 ∨ ordinary^[n] 1 = 2 ∨ ordinary^[n] 1 = 4 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem positive_orbit {u : ℕ} (hu : 0 < u) (n : ℕ) : 0 < ordinary^[n] u := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply', ordinary]
    split <;> omega

/-- The only positive ordinary cycles with maximum at most 2^100 are the
trivial loop and its repeated traversals, conditional on two finite tests. -/
theorem bounded_ordinary (hsmall : SmallCheck) (hgrid : GridCheck)
    {z n : ℕ} (hz : 0 < z) (hn : 0 < n) (hreturn : ordinary^[n] z = z)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2 ^ 100) : z = 1 ∨ z = 2 ∨ z = 4 := by
  by_contra hnot
  let S : ℕ → Prop := fun u => ∃ t < n, ordinary^[t] z = u
  have closed : ∀ u, S u → S (ordinary u) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← Function.iterate_succ_apply' ordinary t z]
    by_cases h : t + 1 < n
    · exact ⟨t + 1, h, rfl⟩
    · exact ⟨0, hn, by rw [show t.succ = n by omega, hreturn]; rfl⟩
  have large : ∀ u, S u → 1 < u := by
    rintro _ ⟨t, ht, rfl⟩
    have hp := positive_orbit hz t
    by_contra! h
    have he : ordinary^[t] z = 1 := by omega
    have hb : ordinary^[n - t] 1 = z := by
      rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel ht.le, hreturn]
    have htiny := from_one (n - t)
    rw [hb] at htiny
    exact hnot htiny
  have bounded : ∀ u, S u → u ≤ 2 ^ 100 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmax t ht
  obtain ⟨k, x, a, C, ho, hlt, hpost⟩ :=
    odd_traversal S ⟨z, 0, hn, rfl⟩ closed large bounded
  obtain ⟨i, hi, hpeak⟩ := peak100 C ho
    ⟨0, C.length_pos, hlt 0 C.length_pos⟩ hsmall hgrid
  exact hpeak.not_ge (bounded _ (hpost i hi))

#print axioms odd_traversal
#print axioms bounded_ordinary
end Winding.Lower
