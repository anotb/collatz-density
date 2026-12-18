import LowerPast
import LowerFilters
import ShiftResidue

/-!
# A bounded cycle forces an entry of the exact integer scan

The rotation and low-bit invariance are from Winding.Shift. All uses
of logarithms are internal to the proof. Once a row is enclosed, its
filters are integer calculations.
-/

namespace Winding.Lower
open Shift

def start (u d e : ℕ) : ℕ := 2 * selectY u d e + 1
def head (y : ℕ) : ℕ := 2 * (y % 2 ^ 15) + 1

/-- The first screening stage uses the seven price bits, a parity bit,
the low fifteen bits of y and the residue of 2y+1 modulo 3^13. -/
def Ticket (u d e : ℕ) : Prop :=
  let y := selectY u d e
  let z := start u d e
  let f := cost u d e
  z % 3 ≠ 0 ∧ Choice d y f ∧
  (d = 0 → scaled u 0 / 128 ≤ (2 ^ 100 - 4) / 6 + 6) ∧
  Front d f (head y) ∧
  (d < 15 → Peak d (head y) ∧ Past d 12 0 0 (z % 3 ^ 13))

theorem head_index {z y : ℕ} (hz : z = 2 * y + 1) : z % 2 ^ 16 = head y := by
  unfold head
  omega

private theorem head_word {z y : ℕ} (hz : z = 2 * y + 1) {j : ℕ} (hj : j ≤ 16) :
    oddCount z j = oddCount (head y) j ∧ offset z j = offset (head y) j := by
  obtain ⟨hc, ho⟩ := residue z 16 j hj
  rw [head_index hz] at hc ho
  exact ⟨(Nat.pow_right_injective (by decide : 1 < 3)) hc, ho⟩

theorem front_head {z y d f : ℕ} (hz : z = 2 * y + 1)
    (hf : Front d f z) : Front d f (head y) := by
  intro j hj ht
  obtain ⟨hc, ho⟩ := head_word hz ht
  rw [← hc, ← ho]
  exact hf j hj ht

theorem peak_head {z y d : ℕ} (hz : z = 2 * y + 1)
    (hf : Peak d z) : Peak d (head y) := by
  intro j hj hodd
  have hc := (head_word hz (show j + 1 ≤ 16 by omega)).1
  have he := (head_word hz hj.le).1
  rw [← hc]
  apply hf j hj
  rw [oddCount_succ, oddCount_succ, he, hodd] at hc
  omega

private theorem top_bound {z y u d e : ℕ} (hz : z = 2 * y + 1)
    (cap : 3 * z + 1 ≤ 2 ^ 100) (he : e < slots d)
    (hs : selectY u d e = y) (hd : d = 0) :
    scaled u 0 / 128 ≤ (2 ^ 100 - 4) / 6 + 6 := by
  subst d
  change e < 7 at he
  unfold selectY at hs
  omega

/-- There are at most 64 offsets per row. Every enclosing integer in
the chosen row admits the same witness, even at a rounding boundary. -/
theorem witness {k : ℕ} {x a : ℕ → ℕ} (C : Cycle k x a)
    (ho : ∀ i < k, x i % 2 = 1) (hf : ∀ i < k, 2 ^ 48 ≤ x i)
    (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100) :
    ∃ i < k, (∀ t : ℕ, 2 ^ 48 ≤ shortcut^[t] (x i)) ∧
      ∃ r < qn, ∃ d ≤ 50, ∀ u : ℕ, Encloses r u →
        ∃ e < slots d, start u d e = x i ∧ Ticket u d e ∧ Virtual d (cost u d e) (x i) := by
  have hclock := lower_rate C Qpos drift.1.le
  have hhalf : ∀ t : ℕ, 2 ^ 48 ≤ t → height t + Q ≤ height (2 * t) :=
    height_half (c := 1) (by norm_num) (by norm_num) Qpos
  obtain ⟨i, hi, high, hrise⟩ := prefix_witness C ho hf height hhalf hclock
  have rise : Rising (x i) := hrise
  have hosi := ho i hi
  have hfi := hf i hi
  let y := x i / 2
  have hz : x i = 2 * y + 1 := by unfold y; omega
  have hy : 2 ^ 47 ≤ y := by omega
  have hlow : (2 : ℝ) ^ 47 < edge (x i) :=
    lt_of_le_of_lt (by exact_mod_cast hy) (edge_lt hz (by omega))
  obtain ⟨hcap, htop, hdist⟩ := edge_cap hz rise high (peak i hi)
  obtain ⟨b, hbb, hbt, r, hr, hrq, hw⟩ := dyadic_grid Qpos hlow htop
  have hr' : r.toNat < qn := by rw [Qeq] at hrq; omega
  rw [← Int.toNat_of_nonneg hr] at hw
  let d := 97 - b
  have hb : b + d = 97 := by unfold d; omega
  obtain ⟨hZ, hZ'⟩ := Z_bounds hr' hw hb hcap
  have hnear : 2 ^ (b + 1) ≤ x i + 12 := by
    have hh := mul_le_mul_of_nonneg_left (grid_range hr').1
      (by positivity : 0 ≤ (2 : ℝ) ^ b)
    rw [edge, hw] at hdist
    have hl : (2 : ℝ) ^ (b + 1) ≤ x i + 12 := by
      rw [pow_succ]
      linarith only [hh, hdist]
    exact_mod_cast hl
  refine ⟨i, hi, high, r.toNat, hr', d, by omega, ?_⟩
  intro u hu
  obtain ⟨e, he, hs, hcost, hfirst⟩ :=
    rounded_witness hz (by omega) rise high hu hw hb hZ
  have hstart : start u d e = x i := by rw [start, hs, ← hz]
  refine ⟨e, he, hstart, ?_, virtual_test hz rise high hZ hZ' hcost hfirst⟩
  unfold Ticket
  dsimp only
  rw [hstart, hs]
  exact ⟨unit_mod_three C hi, choice_test hfirst, top_bound hz (peak i hi) he hs,
    front_head hz (front_test hz rise high hZ hcost), fun hd =>
    ⟨peak_head hz (peak_test C ho peak hi hb hd hnear), past_test C ho hf peak hb hd hi hnear⟩⟩

#print axioms front_head
#print axioms peak_head
#print axioms witness
end Winding.Lower
