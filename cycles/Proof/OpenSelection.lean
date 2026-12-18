module

public import Proof.HistoryScan
public import Proof.OrdinaryBounds

@[expose] public section

/-!
# Strict prefix windows starting before a nonsettling input

This bounded form uses the original minimum and tie rule. The
common-suffix argument is repeated from HistoryRotation, whose lemma
is private. No cycle or recurrence assumption is made.
-/
namespace Winding.History.OpenPath
open Shift

def Nonsettling (w : ℕ) : Prop := ¬ ∃ t : ℕ, ordinary^[t] w = 1

private theorem shortcut_time (z n : ℕ) :
    ∃ t : ℕ, ordinary^[t] z = shortcut^[n] z := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    let u := shortcut^[n] z
    have h : ∃ j, ordinary^[j] u = shortcut u := by
      by_cases he : u%2 = 0
      · exact ⟨1, by rw [Function.iterate_one,ordinary,shortcut,ite_eq_left he,ite_eq_left he]⟩
      have hp : (3*u+1)%2 = 0 := by omega
      exact ⟨2, by
        change ordinary (ordinary u) = shortcut u
        simp only [ordinary,shortcut,ite_eq_right he,ite_eq_left hp]⟩
    obtain ⟨j,hj⟩ := h
    exact ⟨j+t, by rw [Function.iterate_add_apply,ht,Function.iterate_succ_apply']; exact hj⟩

private theorem no_small (hs : SmallDescent 48) {z : ℕ} (hz : z%3 ≠ 0)
    (hh : ∀ t, shortcut^[t] z ≠ 1) : 2^48 ≤ z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_contra! h
    have h₁ : z ≠ 1 := hh 0
    have hd : ∃ j, shortcut^[j] z < z := by
      by_cases h0 : z % 2 = 0
      · exact ⟨1, by rw [Function.iterate_one, shortcut, ite_eq_left h0]; omega⟩
      exact hs z (by omega) h (by omega)
    obtain ⟨j,hj⟩ := hd
    apply (hj.trans h).not_ge
    apply ih _ hj (unit_forward hz j)
    intro i
    rw [← Function.iterate_add_apply]
    exact hh _

theorem stays_high (hs : SmallDescent 48) {w : ℕ} (hw : w%3 ≠ 0)
    (hn : Nonsettling w) : High w := by
  intro j
  apply no_small hs (unit_forward hw j)
  intro i he
  rw [← Function.iterate_add_apply] at he
  obtain ⟨t, ht⟩ := shortcut_time w (i+j)
  exact hn ⟨t, ht.trans he⟩

def Dominates (H : ℕ → ℤ) (p q : ℤ) (D z M : ℕ) : Prop :=
  ∀ i ≤ M, ∀ y s, y%3 ≠ 0 → s ≤ D → s ≤ i → size y s < size z i →
    shortcut^[s] y = shortcut^[i] z → score H p q z i < score H p q y s

variable {p q : ℤ}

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

/-- If d steps precede w, the strictly positive window need only
last through M-d. A tie-optimal history then dominates through M. -/
theorem selected {H : ℕ → ℤ} {D M z d w : ℕ} (hw : w%3 ≠ 0)
    (hm : Optimal H p q D w z d)
    (hr : ∀ j, 0 < j → d+j ≤ M →
      score (best H p q D) p q w j < best H p q D (shortcut^[j] w)) :
    Dominates H p q D z M := by
  have hb : best H p q D w = score H p q z d := by
    obtain ⟨z',d',hm',hb'⟩ := best_spec H p q D hw
    exact le_antisymm (best_le _ _ _ hm.1) (by rw [hb']; exact (hm.2 _ _ hm'.1).1)
  have hd := hm.1.2.2
  intro i him y s hy hsD hsi ht he
  by_cases hi : i ≤ d
  · exact common_suffix hm hi hy hsi ht he
  let j := i-d
  have hj : d+j = i := by unfold j; omega
  have hpath : Path D (shortcut^[j] w) y s := by
    refine ⟨hy,hsD,?_⟩
    rw [he, ← hj, Nat.add_comm, Function.iterate_add_apply, hd]
  have ha := (hr j (by omega) (by omega)).trans_le (best_le H p q hpath)
  rw [← hj, score_add, hd, ← hb]
  exact ha

theorem strict_prefix {H : ℕ → ℤ} {D z M : ℕ} (hz : z%3 ≠ 0)
    (hc : Dominates H p q D z M) (j : ℕ) (hj : 0 < j) (hM : j ≤ M) :
    H z + 1 + p * oddCount z j ≤ H (shortcut^[j] z) + q * j := by
  have ha : size (shortcut^[j] z) 0 < size z j := by
    rw [size,oddCount_zero,size]
    omega
  have he := hc j hM _ 0 (unit_forward hz j) (Nat.zero_le _) (Nat.zero_le _) ha rfl
  simp only [score, oddCount_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero] at he
  omega

end Winding.History.OpenPath
