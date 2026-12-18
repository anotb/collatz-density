import MantissaWord

/-!
# Mandatory binary prefixes on any positive orbit avoiding 1
-/

namespace Winding.Mantissa

/-- Occurrence of an odd input in a given leading binary interval. -/
def begins (z b : ℕ) : Prop :=
  z % 2 = 1 ∧ ∃ m : ℕ, b * 2^m ≤ z ∧ z < (b+1) * 2^m

private theorem split_pow {z : ℕ} (hz : 0 < z) :
    ∃ k y : ℕ, y % 2 = 1 ∧ 2^k * y = z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : z % 2 = 1
    · exact ⟨0, z, h, by simp⟩
    obtain ⟨k, y, ho, he⟩ := ih (z/2) (by omega) (by omega)
    exact ⟨k+1, y, ho, by rw [pow_succ', mul_assoc, he]; omega⟩

private theorem halves (k z : ℕ) : ordinary^[k] (2^k * z) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h (n : ℕ) : ordinary (2*n) = n := by unfold ordinary; split <;> omega
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, h, ih]

private theorem closure {z y : ℕ} {R : ℕ → ℕ} (e : ∀ w, ∃ t, ordinary^[t] w = R w)
    (h : ∃ k, ordinary^[k] z = y) (i : ℕ) : ∃ j, ordinary^[j] z = R^[i] y := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨t, ht⟩ := e (R^[i] y)
    exact ⟨t+j, by rw [Function.iterate_add_apply, hj, ht, Function.iterate_succ_apply']⟩

private theorem via_shortcut {z y : ℕ} (h : ∃ k, ordinary^[k] z = y)
    (i : ℕ) : ∃ j, ordinary^[j] z = shortcut^[i] y := by
  apply closure _ h
  intro w
  by_cases hw : w % 2 = 0
  · exact ⟨1, by simp [shortcut, ordinary, hw]⟩
  refine ⟨2, ?_⟩
  have hh : (3*w + 1) % 2 = 0 := by omega
  simp [Function.iterate_succ_apply, ordinary, shortcut, hw, hh]

private theorem high {z : ℕ} (hs : SmallDescent 48) (hz : 0 < z)
    (hn : ∀ t : ℕ, ordinary^[t] z ≠ 1) (t : ℕ) : 2^48 ≤ ordinary^[t] z := by
  have positive (v : ℕ) (hv : 0 < v) : 0 < ordinary v := by
    unfold ordinary
    split <;> omega
  have hp (j : ℕ) : 0 < ordinary^[j] z := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact positive _ ih
  have main (n : ℕ) (h : ∃ j, ordinary^[j] z = n) : 2^48 ≤ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨i, hi⟩ := h
      have h₀ := hp i
      have h₁ := hn i
      rw [hi] at h₀ h₁
      by_contra! hlt
      have hh : ∃ s, shortcut^[s] n < n := by
        by_cases ho : n % 2 = 1
        · exact hs n (by omega) hlt ho
        exact ⟨1, by rw [Function.iterate_one, shortcut, ite_eq_left (by omega)]; omega⟩
      obtain ⟨s, hsmall⟩ := hh
      exact hlt.not_ge ((ih _ hsmall (via_shortcut ⟨i, hi⟩ s)).trans hsmall.le)
  exact main _ ⟨t, rfl⟩

/-- After reaching the first odd input, the following odd input is prime to 3. -/
theorem odd_stream {z : ℕ} (hs : SmallDescent 48) (hz : 0 < z)
    (hn : ∀ t : ℕ, ordinary^[t] z ≠ 1) :
    ∃ x a : ℕ → ℕ, Path x a ∧ ∀ i, ∃ j, ordinary^[j] z = x i := by
  obtain ⟨k, w, ho, he⟩ := split_pow hz
  have steps (y : ℕ) : ∃ d v : ℕ, v % 2 = 1 ∧ 2^d * v = 3*y+1 :=
    split_pow (by omega)
  choose d f hf eq using steps
  let x := fun i => f^[i+1] w
  have next (i : ℕ) : x (i+1) = f (x i) :=
    Function.iterate_succ_apply' f (i+1) w
  have reach (i : ℕ) : ∃ j, ordinary^[j] z = x i := by
    have one (y : ℕ) (h : y % 2 = 1) : ordinary^[d y + 1] y = f y := by
      rw [Function.iterate_succ_apply, ordinary, ite_eq_right (by omega), ← eq y, halves]
    induction i with
    | zero =>
      exact ⟨d w + 1 + k, by
        rw [Function.iterate_add_apply, ← he, halves, one w ho]
        rfl⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨d (x i) + 1 + t, by
        rw [Function.iterate_add_apply, ht, next i, one (x i)]
        rw [show x i = f (f^[i] w) from Function.iterate_succ_apply' f i w]
        exact hf _⟩
  have xe (i : ℕ) : x i = f (f^[i] w) := Function.iterate_succ_apply' f i w
  refine ⟨x, fun i => d (x i), ⟨?_, ?_, ?_, ?_⟩, reach⟩
  · intro i
    rw [xe]
    exact hf _
  · intro i
    rw [xe]
    exact next_unit (eq _)
  · intro i
    rw [next i]
    exact eq _
  intro i t
  obtain ⟨j, hj⟩ := via_shortcut (reach i) t
  rw [← hj]
  exact high hs hz hn j

/-- Any nonsettling start sees every prescribed positive leading word of at most
43 bits among odd values, arbitrarily late in its ordinary trajectory. -/
theorem unavoidable (hs : SmallDescent 48) (hg : GridDescent 48 88 Q)
    {z : ℕ} (hz : 0 < z) (hn : ∀ t : ℕ, ordinary^[t] z ≠ 1)
    (b : ℕ) (hb : 0 < b) (hb' : b < 2^43) (s : ℕ) :
    ∃ t ≥ s, begins (ordinary^[t] z) b := by
  have hp : 0 < ordinary^[s] z := by
    have := high hs hz hn s
    omega
  have hno (i : ℕ) : ordinary^[i] (ordinary^[s] z) ≠ 1 := by
    rw [← Function.iterate_add_apply]
    exact hn _
  obtain ⟨x, a, h, r⟩ := odd_stream hs hp hno
  obtain ⟨i, m, _, lo, up⟩ := leading h hg b hb hb'
  obtain ⟨j, hj⟩ := r i
  exact ⟨j+s, by omega, by rw [Function.iterate_add_apply, hj]; exact ⟨h.odd _, m, lo, up⟩⟩

#print axioms odd_stream
#print axioms unavoidable
end Winding.Mantissa
