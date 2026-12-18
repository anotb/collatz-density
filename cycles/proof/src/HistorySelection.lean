import HistoryBasin

/-!
# A minimizing incoming history

At a fixed endpoint w we allow every unit input with a path of at
most D shortcuts into w. Among equal transported heights we minimize
length plus odd count. That one secondary statistic handles both
an empty competitor and a shorter odd count at equal length.
-/
namespace Winding.History
open Shift Finset

def score (H : ℕ → ℤ) (p q : ℤ) (z i : ℕ) : ℤ :=
  H z + p * oddCount z i - q * i

def size (z i : ℕ) := i + oddCount z i

def Path (D w z i : ℕ) : Prop :=
  z % 3 ≠ 0 ∧ i ≤ D ∧ shortcut^[i] z = w

def Optimal (H : ℕ → ℤ) (p q : ℤ) (D w z d : ℕ) : Prop :=
  Path D w z d ∧ ∀ y s, Path D w y s →
    score H p q z d ≤ score H p q y s ∧
    (size y s < size z d → score H p q z d < score H p q y s)

private theorem finite_path {D w z i : ℕ} (h : Path D w z i) :
    z ≤ 2^D * w := by
  calc
    z ≤ 3 ^ oddCount z i * z := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2 ^ i * shortcut^[i] z := by rw [affine]; exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [h.2.2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.2.1)

theorem optimal_exists (H : ℕ → ℤ) (p q : ℤ) (D : ℕ) {w : ℕ} (hw : w % 3 ≠ 0) :
    ∃ a : ℕ × ℕ, Optimal H p q D w a.1 a.2 := by
  classical
  let A := (range (2^D*w+1) ×ˢ range (D+1)).filter (fun a => Path D w a.1 a.2)
  have mem (z i : ℕ) : (z,i) ∈ A ↔ Path D w z i := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (finite_path h)),
       mem_range.mpr (Nat.lt_succ_of_le h.2.1)⟩,h⟩
  have nonempty : A.Nonempty := ⟨(w,0),(mem w 0).mpr ⟨hw, Nat.zero_le _, rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ :=
    exists_min_image A (fun a => score H p q a.1 a.2) nonempty
  let B := A.filter (fun b => score H p q b.1 b.2 = score H p q a.1 a.2)
  have bn : B.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨b, hb, hs⟩ := exists_min_image B (fun b => size b.1 b.2) bn
  obtain ⟨hc, he⟩ := mem_filter.mp hb
  refine ⟨b,(mem b.1 b.2).mp hc, ?_⟩
  intro y s hy
  have hm := hmin (y,s) ((mem y s).mpr hy)
  rw [he]
  refine ⟨hm,fun hlt => lt_of_le_of_ne hm ?_⟩
  intro h
  exact hlt.not_ge (hs (y,s) (mem_filter.mpr ⟨(mem y s).mpr hy,h.symm⟩))

noncomputable def best (H : ℕ → ℤ) (p q : ℤ) (D w : ℕ) : ℤ :=
  if h : w % 3 ≠ 0 then
    let a := (optimal_exists H p q D h).choose
    score H p q a.1 a.2
  else H w

theorem best_spec (H : ℕ → ℤ) (p q : ℤ) (D : ℕ) {w : ℕ} (hw : w % 3 ≠ 0) :
    ∃ z d, Optimal H p q D w z d ∧ best H p q D w = score H p q z d := by
  have h := optimal_exists H p q D hw
  refine ⟨h.choose.1,h.choose.2,h.choose_spec,?_⟩
  rw [best, dite_eq_left hw]

theorem best_le (H : ℕ → ℤ) (p q : ℤ) {D w z d : ℕ} (hd : Path D w z d) :
    best H p q D w ≤ score H p q z d := by
  have hw : w % 3 ≠ 0 := by rw [← hd.2.2]; exact unit_forward hd.1 _
  obtain ⟨y,s,hm,he⟩ := best_spec H p q D hw
  rw [he]
  exact (hm.2 z d hd).1

theorem score_add (H : ℕ → ℤ) (p q : ℤ) (z i j : ℕ) :
    score H p q z (i+j) =
      score H p q z i + p * oddCount (shortcut^[i] z) j - q * j := by
  unfold score
  rw [oddCount_add, Nat.cast_add, Nat.cast_add]
  ring

theorem size_add (z i j : ℕ) :
    size z (i+j) = size z i + size (shortcut^[i] z) j := by
  unfold size
  rw [oddCount_add]
  omega

#print axioms optimal_exists
#print axioms best_spec
#print axioms best_le
#print axioms score_add
end Winding.History
