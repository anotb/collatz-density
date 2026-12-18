import HistorySelection

/-!
# A common source

Rotate using the minimum height of an incoming path. Then move back
to a minimizing source. A competitor ending before the chosen cycle
point can be extended by the common suffix. A competitor ending later
is strictly more expensive by the rotation inequality itself.
-/
namespace Winding.History
open Shift

def Dominant (H : ℕ → ℤ) (p q : ℤ) (D z : ℕ) : Prop :=
  ∀ i y s, y%3 ≠ 0 → s ≤ D → s ≤ i → size y s < size z i →
    shortcut^[s] y = shortcut^[i] z → score H p q z i < score H p q y s

variable {k : ℕ} {x a : ℕ → ℕ} {p q : ℤ}

/-- Rotate on the full shortcut period, without demanding an odd endpoint. -/
theorem rotated (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hf : High (x 0)) (B : ℕ → ℤ)
    (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ w, w % 3 ≠ 0 ∧ High w ∧
      ∀ j, 0 < j → score B p q w j < B (shortcut^[j] w) := by
  obtain ⟨he,hc⟩ := on_clock C ho k le_rfl
  rw [C.closed] at he
  have hn : 0 < clock k a := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, oddCount_zero] at hc
    exact C.length_pos.ne hc
  let Δ := fun t : ℕ => B (shortcut^[t] (x 0)) + q * (t : ℤ) - p * (oddCount (x 0) t : ℤ)
  have hd : ∀ t, Δ t < Δ (t + clock k a) := by
    intro t
    unfold Δ
    rw [Function.iterate_add_apply, he, Nat.add_comm t (clock k a), oddCount_add, he,
      hc, Nat.cast_add, Nat.cast_add]
    linarith only [h]
  obtain ⟨i,_,hm⟩ := last_minimum hn Δ hd
  refine ⟨shortcut^[i] (x 0), unit_forward (unit_mod_three C C.length_pos) i,
    high_forward hf i, ?_⟩
  intro j hj
  have hlt := hm (i+j) (by omega)
  unfold Δ at hlt
  rw [oddCount_add, Nat.add_comm i j, Function.iterate_add_apply, Nat.cast_add,
    Nat.cast_add] at hlt
  unfold score
  linarith only [hlt]

private theorem common_suffix {H : ℕ → ℤ} {D w z d y i s : ℕ}
    (hm : Optimal H p q D w z d) (hi : i ≤ d) (hy : y%3 ≠ 0) (hs : s ≤ i)
    (ht : size y s < size z i) (he : shortcut^[s] y = shortcut^[i] z) :
    score H p q z i < score H p q y s := by
  let j := d-i
  have hj : i+j = d := by unfold j; omega
  have hp : Path D w y (s+j) := by
    have hd := hm.1.2.1
    refine ⟨hy, by omega, ?_⟩
    rw [Nat.add_comm, Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      Nat.add_comm j i, hj, hm.1.2.2]
  have hl : size y (s+j) < size z d := by
    rw [← hj, size_add y, size_add z, he]
    omega
  have h := (hm.2 _ _ hp).2 hl
  rw [← hj, score_add, score_add, he] at h
  omega

theorem selected (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48)
    (H : ℕ → ℤ) (D : ℕ) (h : (k : ℤ) * p < (clock k a : ℤ) * q) :
    ∃ z, z % 3 ≠ 0 ∧ High z ∧ Dominant H p q D z := by
  obtain ⟨w,hw,high,hr⟩ := rotated C ho (cycle_high C ho hnt hs) (best H p q D) h
  obtain ⟨z,d,hm,hb⟩ := best_spec H p q D hw
  have hz := hm.1.1
  have hd := hm.1.2.2
  refine ⟨z,hz,high_before hs hz hd high,?_⟩
  intro i y s hy hsD hsi ht he
  by_cases hi : i ≤ d
  · exact common_suffix hm hi hy hsi ht he
  let j := i-d
  have hj : d+j = i := by unfold j; omega
  have hpath : Path D (shortcut^[j] w) y s := by
    refine ⟨hy,hsD,?_⟩
    rw [he, ← hj, Nat.add_comm, Function.iterate_add_apply, hd]
  have ha := (hr j (by omega)).trans_le (best_le H p q hpath)
  rw [← hj, score_add, hd, ← hb]
  exact ha

theorem strict_prefix {H : ℕ → ℤ} {D z : ℕ} (hz : z%3 ≠ 0)
    (hc : Dominant H p q D z) (j : ℕ) (hj : 0 < j) :
    H z + 1 + p * oddCount z j ≤ H (shortcut^[j] z) + q * j := by
  have ha : size (shortcut^[j] z) 0 < size z j := by
    rw [size,oddCount_zero,size]
    omega
  have he := hc j _ 0 (unit_forward hz j) (Nat.zero_le _) (Nat.zero_le _) ha rfl
  simp only [score, oddCount_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero] at he
  omega

#print axioms rotated
#print axioms selected
#print axioms strict_prefix
end Winding.History
