import ShiftProducts

/-!
# Normalized three-column products

The high-high product and the two truncated cross terms are added
before the normalization decision. The ignored exponent is reconstructed
in the proof from the total product, allowing an intermediate result
arbitrarily close to a power of two.
-/
namespace Winding.SlopeProducts
open Shift Real
noncomputable section

abbrev D : ℕ := 2^127

def Entry (q r a : ℕ) : Prop :=
  a = ⌊(D : ℝ) * grid q r⌋₊

def Normal (n : ℕ) : Prop := D ≤ n ∧ n < 2*D

def fold (a b : ℕ) : ℕ :=
  if product a b < 2*D then product a b else product a b / 2

def carry (a b : ℕ) : ℕ :=
  if product a b < 2*D then 1 else 2

def totalCarry (a b c : ℕ) : ℕ := carry b c * carry a (fold b c)
def combined (a b c : ℕ) : ℕ := fold a (fold b c)

variable {q i j k a b c r : ℕ}

theorem restore (a b : ℕ) : carry a b * fold a b = product a b := by
  unfold carry fold
  split
  · simp
  · unfold product
    omega

theorem carry_range (a b : ℕ) : carry a b = 1 ∨ carry a b = 2 := by
  unfold carry
  split <;> simp

theorem normal_fold (ha : Normal a) (hb : Normal b) : Normal (fold a b) := by
  have low (x : ℕ) (hx : Normal x) : 2^63 ≤ x / 2^64 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ)^64)).mpr
    exact hx.1
  have hab := Nat.mul_le_mul (low a ha) (low b hb)
  have lo : D ≤ product a b := by
    change (2:ℕ)^127 ≤ 2*((a/2^64)*(b/2^64) +
      ((a/2^64)*(b%2^64))/2^64 + ((b/2^64)*(a%2^64))/2^64)
    omega
  have hi : product a b < 4*D := by
    have h := Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    have low : product a b * D ≤ a*b := (product_bounds a b).1
    exact low.trans_lt (h.trans_eq (by ring))
  unfold Normal fold
  split <;> omega

private theorem grid_lo {q r : ℕ} : 1 ≤ grid q r := by
  unfold grid
  exact one_le_rpow (by norm_num) (by positivity)

private theorem grid_hi (hr : r < q) : grid q r < 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold grid
  rw [Int.cast_natCast,Int.cast_natCast]
  exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    ((div_lt_one hq).mpr (by exact_mod_cast hr))).trans_eq (rpow_one _)

theorem normal_entry (hr : r < q) (ha : Entry q r a) : Normal a := by
  have hp : 0 < (D : ℝ) := by unfold D; positivity
  unfold Entry at ha
  rw [ha]
  have hg := grid_pos q r
  refine ⟨Nat.le_floor (by exact le_mul_of_one_le_right hp.le grid_lo),?_⟩
  rw [Nat.floor_lt (mul_pos hp hg).le,Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left (grid_hi hr) hp

private def Estimate (x : ℝ) (a : ℕ) (e : ℝ) : Prop :=
  (a : ℝ) ≤ D * x ∧ D * x - a ≤ e

private theorem initial (ha : Entry q r a) : Estimate (grid q r) a 1 := by
  have hp : 0 < (D : ℝ) := by unfold D; positivity
  unfold Entry at ha
  rw [ha]
  exact ⟨Nat.floor_le (mul_pos hp (grid_pos q r)).le,
    by linarith only [Nat.lt_floor_add_one ((D : ℝ)*grid q r)]⟩

/-- The right factor may have been divided by a previously recorded
carry c. Charge the full discarded product error to that carry. -/
private theorem step {x y e f t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : y ≤ t)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hn : Normal a)
    (ha : Estimate x a e) (hb : Estimate y (c*b) f) :
    Estimate (x*y) (c*product a b) (e*t + 2*f + 6*c) := by
  have hd : 0 < (D : ℝ) := by unfold D; positivity
  have hn' : (a : ℝ) ≤ 2*D := by exact_mod_cast hn.2.le
  have hr : (product a b : ℝ)*D ≤ (a:ℝ)*b := by exact_mod_cast (product_bounds a b).1
  have hs : (a:ℝ)*b < ((product a b:ℝ)+6)*D := by exact_mod_cast (product_bounds a b).2
  have hb1 := hb.1
  have hb2 := hb.2
  rw [Nat.cast_mul] at hb1 hb2
  unfold Estimate
  rw [Nat.cast_mul]
  constructor
  · apply (mul_le_mul_iff_left₀ hd).mp
    have h := mul_le_mul ha.1 hb1 (by positivity) (mul_nonneg hd.le hx)
    linarith only [h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) c)]
  · apply (mul_le_mul_iff_left₀ hd).mp
    have h₁ := mul_le_mul_of_nonneg_right ha.2 (mul_nonneg hd.le hy)
    have h₂ := mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg (α:=ℝ) a)
    have h₃ := mul_le_mul_of_nonneg_right ht (mul_nonneg he hd.le)
    have h₄ := mul_le_mul_of_nonneg_right hn' hf
    have h₅ := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α:=ℝ) c)
    linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Restore both carry factors first. This estimate has no nonzero-residue
assumption at either multiplication. -/
theorem combined_bounds (hi : i < q) (hj : j < q) (hk : k < q)
    (ha : Entry q i a) (hb : Entry q j b) (hc : Entry q k c) :
    Normal (combined a b c) ∧
    (totalCarry a b c : ℝ) * combined a b c ≤ (D : ℝ) * grid q (i + (j + k) : ℕ) ∧
    (D : ℝ) * grid q (i + (j + k) : ℕ) - (totalCarry a b c : ℝ) * combined a b c ≤ 36 := by
  have hn := normal_entry hi ha
  have hn' := normal_entry hj hb
  have hn'' := normal_entry hk hc
  have h₁ : Estimate (grid q k) (1*c) 1 := by simpa using initial hc
  have h₂ := step (grid_pos q j).le (grid_pos q k).le (grid_hi hk).le
    (by norm_num) (by norm_num) hn' (initial hb) h₁
  have h₃ : Estimate (grid q j * grid q k) (carry b c * fold b c) 10 := by
    rw [restore]
    norm_num at h₂
    exact h₂
  have h₄ : grid q j * grid q k ≤ 4 := by
    exact (mul_le_mul (grid_hi hj).le (grid_hi hk).le (grid_pos q k).le
      (by norm_num)).trans (by norm_num)
  have h₅ := step (grid_pos q i).le (mul_pos (grid_pos q j) (grid_pos q k)).le
    h₄ (by norm_num) (by norm_num) hn (initial ha) h₃
  have ht : carry b c ≤ 2 := by rcases carry_range b c with h|h <;> omega
  have he : ((1:ℝ)*4+2*10+6*carry b c) ≤ 36 := by
    linarith only [show (carry b c:ℝ) ≤ 2 by exact_mod_cast ht]
  have hz : totalCarry a b c * combined a b c = carry b c * product a (fold b c) := by
    rw [totalCarry,combined,mul_assoc,restore]
  have hz' := congrArg (Nat.cast : ℕ → ℝ) hz
  rw [Nat.cast_mul] at hz'
  refine ⟨normal_fold hn (normal_fold hn' hn''),?_⟩
  rw [hz',Nat.cast_add,Nat.cast_add,grid_mul,grid_mul]
  exact ⟨h₅.1,h₅.2.trans he⟩

#print axioms restore
#print axioms normal_fold
#print axioms normal_entry
#print axioms combined_bounds
end
end Winding.SlopeProducts
