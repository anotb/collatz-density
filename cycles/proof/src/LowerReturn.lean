import LowerPacked

/-!
# The fast descent branch

For twelve-bit words, the cap test detects an actual descent through
the floor within the current block. Every successful 64-block run
therefore has a shortcut descent witness of length at most 768.
-/

namespace Winding.Lower
open Shift Finset

private theorem local_image {r n : ℕ} (hr : r < 2 ^ n) :
    ∀ i ≤ n, shortcut^[i] r < 2 ^ (n-i) * coeff r i := by
  intro i
  induction i with
  | zero => simpa [coeff] using hr
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    unfold coeff at h ⊢
    rw [show n-i = n-(i+1)+1 by omega, pow_succ', mul_assoc] at h
    rw [Function.iterate_succ_apply', oddCount_succ, pow_add, ← mul_assoc]
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    rw [shortcut_eq]
    rcases (show shortcut^[i] r % 2 = 0 ∨ shortcut^[i] r % 2 = 1 by omega) with he | he
    · rw [he, pow_zero, one_mul, add_zero, mul_one]
      exact h
    · rw [he, pow_one]
      omega

theorem image_lt {r n : ℕ} (hr : r < 2 ^ n) : shortcut^[n] r < coeff r n := by
  simpa only [Nat.sub_self, pow_zero, one_mul] using local_image hr n le_rfl

/-- The integer test uses the coefficient at the low twelve bits of z. -/
theorem cap_sound {z j : ℕ} (hj : j ≤ 12)
    (h : z < 2 ^ 41 * ((128 * 2 ^ j) / coeff (z % 4096) j)) :
    shortcut^[j] z < 2 ^ 48 := by
  have h12 := (residue z 12 j hj).1
  change coeff z j = coeff (z % 4096) j at h12
  rw [← h12, (residue z j j le_rfl).1] at h
  let p := coeff (z % 2 ^ j) j
  have hdec : 2 ^ 41 = (2 : ℕ) ^ (41-j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsmall : z / 2 ^ j < 2 ^ (41-j) * ((128 * 2 ^ j) / p) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [hdec] at h
    rw [mul_right_comm]
    exact h
  have hi := image_lt (Nat.mod_lt z (by positivity : 0 < 2 ^ j))
  rw [jump z j]
  calc
    _ < p * (z / 2 ^ j + 1) := by rw [mul_add, mul_one]; exact Nat.add_lt_add_left hi _
    _ ≤ p * (2 ^ (41-j) * ((128 * 2 ^ j) / p)) := Nat.mul_le_mul_left p hsmall
    _ = 2 ^ (41-j) * ((128 * 2 ^ j) / p * p) := by ring
    _ ≤ 2 ^ (41-j) * (128 * 2 ^ j) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 2 ^ 48 := by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add, show 41-j+(7+j)=48 by omega]

def descentCap (r : ℕ) :=
  (range 13).sup fun j => 128 * 2 ^ j / coeff r j

theorem cap_witness {z : ℕ} (h : z < 2 ^ 41 * descentCap (z % 4096)) :
    ∃ j ≤ 12, shortcut^[j] z < 2 ^ 48 := by
  by_contra! hn
  have hc : descentCap (z % 4096) ≤ z / 2 ^ 41 := by
    apply Finset.sup_le_iff.mpr
    intro j hj
    have h12 : j ≤ 12 := Nat.le_of_lt_succ (mem_range.mp hj)
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    exact le_of_not_gt (fun he => (cap_sound h12 he).not_ge (hn j h12))
  have bound := (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ 41)).mp hc
  rw [mul_comm] at bound
  exact h.not_ge bound

/-- The guard on the fast path returns an unresolved input for separate verification. -/
def Fast : ℕ → ℕ → Prop
  | 0, z => z < 2 ^ 48
  | n+1, z => z < 2 ^ 41 * descentCap (z % 4096) ∨
    (z < 2 ^ 120 ∧ Fast n (nextZ z))

theorem fast_sound {n z : ℕ} (h : Fast n z) :
    ∃ t ≤ 12*n, shortcut^[t] z < 2 ^ 48 := by
  induction n generalizing z with
  | zero => exact ⟨0, Nat.zero_le _, h⟩
  | succ n ih =>
    rcases h with h | ⟨_, h⟩
    · obtain ⟨t, ht, hret⟩ := cap_witness h
      exact ⟨t, by omega, hret⟩
    · obtain ⟨t, ht, hret⟩ := ih h
      rw [nextZ_eq, ← Function.iterate_add_apply] at hret
      exact ⟨t+12, by omega, hret⟩

def ReturnCheck (A : Factors) (T : Screens) (C : Costs) : Prop :=
  TableValid A ∧ ScreensValid T C ∧
  ∀ r < qn, ∀ d ≤ 50, ∀ e < slots d, Packed T (row A r) d e →
    let z := 2 * (whole (row A r) d - e) + 1
    Fast 64 z ∨ ∃ t ≤ 100000, shortcut^[t] z < 2 ^ 48

theorem return_scan {A : Factors} {T : Screens} {C : Costs}
    (h : ReturnCheck A T C) : PackedCheck A T C := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro r hr d hd e he hp
  rcases h.2.2 r hr d hd e he hp with hfast | hslow
  · obtain ⟨t, ht, hret⟩ := fast_sound hfast
    exact ⟨t, by omega, hret⟩
  · exact hslow

theorem ordinary100 {A : Factors} {T : Screens} {C : Costs}
    (hsmall : SmallCheck) (hgrid : ReturnCheck A T C)
    {z n : ℕ} (hz : 0 < z) (hn : 0 < n) (hreturn : ordinary^[n] z = z)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2 ^ 100) : z = 1 ∨ z = 2 ∨ z = 4 :=
  packed_ordinary hsmall (return_scan hgrid) hz hn hreturn hmax

#print axioms image_lt
#print axioms cap_sound
#print axioms cap_witness
#print axioms fast_sound
#print axioms return_scan
#print axioms ordinary100
end Winding.Lower
