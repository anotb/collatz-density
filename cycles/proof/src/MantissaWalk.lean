import Period

/-!
# An integer walk which cannot skip a prescribed level upwards

The integer heights K are adjusted by the rounded odd clock.
When K decreases by one, the walk moves backwards by v-1.
-/

namespace Winding.Mantissa

abbrev Q : ℤ := 11571718688839
abbrev P : ℤ := 18340740190704
abbrev V : ℤ := 6162414764360
abbrev span : ℕ := 23143437377678
abbrev skip : ℕ := 5409303924479

/-- Last visit at or below a level before a fixed terminal date. -/
theorem last_le (w : ℕ → ℤ) (n : ℕ) (l : ℤ) (hw : ∀ i, w (i+1) ≤ w i + 1)
    (hs : w 0 ≤ l) (he : l < w n) :
    ∃ i < n, w i = l ∧ ∀ j, i < j → j ≤ n → l < w j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : w n ≤ l
    · have := hw n
      refine ⟨n, by omega, by omega, ?_⟩
      intro j hj hj'
      simpa only [show j = n + 1 by omega] using he
    obtain ⟨i, hi, h, ht⟩ := ih (by omega)
    refine ⟨i, by omega, h, ?_⟩
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj' with h' | h'
    · exact h'.symm ▸ he
    · exact ht j hj (by omega)

/-- Inverting the rotation turns a loss of one in K into a backward jump.
After the last upward crossing the whole next block must have zero loss. -/
theorem track {v u : ℤ} (hv : 0 < v) (inv : P * v = Q * u + 1)
    {n d : ℕ} (hd : (d : ℤ) ≤ v) (K : ℕ → ℤ)
    (dec : ∀ i, K (i+1) ≤ K i)
    (cost : v * K 0 + Q + d ≤ v * K n + n) (j : ℤ) :
    ∃ (i : ℕ) (m : ℤ), i + d < n ∧
      K i + P * i = j + Q * m ∧ ∀ s ≤ d, K (i+s) = K i := by
  let w := fun i : ℕ => v * K i + (i : ℤ)
  have hw (i : ℕ) : w (i+1) ≤ w i + 1 := by
    have := mul_le_mul_of_nonneg_left (dec i) hv.le
    dsimp [w]
    omega
  let l := w 0 + (v * j - w 0) % Q
  have endbound : l + (d : ℤ) < w n := by
    have hlo := Int.emod_lt_of_pos (v * j - w 0) (by decide : 0 < Q)
    dsimp only [l, w] at *
    omega
  obtain ⟨i, hi, eq, last⟩ := last_le w n l hw
    (le_add_of_nonneg_right (Int.emod_nonneg _ (by decide : Q ≠ 0))) (by omega)
  have hsteps (s : ℕ) : w (i+s) ≤ l + s := by
    induction s with
    | zero => simpa using eq.le
    | succ s ih =>
      rw [← Nat.add_assoc]
      have := hw (i+s)
      omega
  have hs : i + d < n := by
    have := hsteps (n - i)
    rw [Nat.add_sub_of_le hi.le] at this
    omega
  have flat (s : ℕ) (h : s ≤ d) : K (i+s) = K i := by
    by_cases hz : s = 0
    · simp [hz]
    have hh := last (i+s) (by omega) (by omega)
    have h' := hsteps s
    dsimp only [w] at hh h' eq
    apply le_antisymm
    · exact le_of_mul_le_mul_left (by omega : v * K (i+s) ≤ v * K i) hv
    · by_contra! hn
      have := mul_le_mul_of_nonneg_left (show K (i+s) + 1 ≤ K i by omega) hv.le
      rw [mul_add, mul_one] at this
      omega
  let c := (v * j - w 0) / Q
  have lift : v * K i + (i : ℤ) = v * j - Q * c := by
    rw [show v * K i + (i : ℤ) = w i by rfl, eq]
    dsimp only [l, c]
    have := Int.emod_add_mul_ediv (v * j - w 0) Q
    omega
  refine ⟨i, u * (j - K i) - P * c, hs, ?_, flat⟩
  rw [show (i : ℤ) = v * j - Q * c - v * K i by omega]
  rw [mul_sub, mul_sub, ← mul_assoc, inv, ← mul_assoc P v]
  rw [inv]
  ring

abbrev longSpan : ℕ := 2686485484194355
abbrev longRun : ℕ := 52449289519716

theorem pair (K : ℕ → ℤ) (dec : ∀ i, K (i+1) ≤ K i)
    (cost : K 0 ≤ K span + 1) (j : ℤ) :
    ∃ (i : ℕ) (m : ℤ), i + skip < span ∧
      K i + P * i = j + Q * m ∧ K (i + skip) = K i := by
  obtain ⟨i, m, hi, hm, hh⟩ := track (v := V) (u := 9767196315401) (n := span)
    (d := skip) (by decide) (by decide) (by decide) K dec
    (by unfold V Q span skip at *; omega) j
  exact ⟨i, m, hi, hm, hh _ le_rfl⟩

theorem whole_row (K : ℕ → ℤ) (dec : ∀ i, K (i+1) ≤ K i)
    (cost : K 0 ≤ K longSpan + 50) (j : ℤ) :
    ∃ (i : ℕ) (m : ℤ), i + longRun < longSpan ∧
      K i + P * i = j + Q * m ∧ ∀ s ≤ longRun, K (i+s) = K i :=
  track (v := 52449289519716) (u := 83130157078217)
    (by decide) (by decide) (by decide) K dec
    (by unfold Q longRun longSpan at *; omega) j

#print axioms last_le
#print axioms track
#print axioms pair
#print axioms whole_row
end Winding.Mantissa
