import ShiftResidue

/-!
# The rounded byte and the first shifted lookup

All quantities after the mantissa enclosure are natural numbers. A zero
threshold rejects a word. The other thresholds encode one plus an allowed
maximum, so the lookup comparison is strict.
-/

namespace Winding.Shift

noncomputable def scaled (U : ℝ) : ℕ := ⌊128 * U⌋₊

def decode (m : ℕ) : ℕ := 4 * (m / 256) + 3

def digit (m : ℕ) : ℕ := m % 256 - 96

def initial (f : ℕ) : ℕ := 3073 - 32 * f

def Encloses (Y U : ℝ) : Prop := Y ≤ U ∧ U - Y ≤ 1 / 32768

variable {z J L m f : ℕ} {Y U : ℝ}

/-- One byte both identifies the starting integer and controls its virtual error. -/
theorem rounded (he : Eligible z Y J) (hu : Encloses Y U) :
    96 ≤ scaled U % 256 ∧ scaled U % 256 ≤ 149 ∧
    decode (scaled U) = z ∧
    (digit (scaled U) : ℝ) - 1 / 256 ≤ 128 * delta z Y ∧
    128 * delta z Y < digit (scaled U) + 1 := by
  obtain ⟨ho, _, hlo, hhi, _⟩ := he
  obtain ⟨huy, herr⟩ := hu
  obtain ⟨a, rfl⟩ : ∃ a, z = 4 * a + 3 := ⟨z / 4, by omega⟩
  have hd : delta (4 * a + 3) Y = Y - (2 * a + 3 / 4) := by
    unfold delta
    push_cast
    ring
  have hp : 0 ≤ 128 * U := by linarith only [hd, hlo, huy, Nat.cast_nonneg (α := ℝ) a]
  have h₁ : 256 * a + 96 ≤ scaled U := by
    apply Nat.le_floor
    push_cast
    linarith only [hd, hlo, huy]
  have h₂ : scaled U < 256 * a + 150 := by
    apply (Nat.floor_lt hp).mpr
    push_cast
    linarith only [hd, hhi, herr]
  have h₃ : (scaled U : ℝ) = 256 * a + 96 + (digit (scaled U) : ℝ) := by
    exact_mod_cast (show scaled U = 256 * a + 96 + digit (scaled U) by unfold digit; omega)
  have h₄ : (scaled U : ℝ) ≤ 128 * U := Nat.floor_le hp
  have h₅ : 128 * U < (scaled U : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨by omega, by omega, by unfold decode; omega,
    by linarith only [h₃, h₄, hd, herr], by linarith only [h₃, h₅, hd, huy]⟩

/-- Adjacent shifts cannot both be admitted by the byte filter. -/
theorem no_adjacent (h₁ : 96 ≤ m % 256) (h₂ : m % 256 ≤ 149) :
    m / 2 % 256 < 96 ∨ 149 < m / 2 % 256 := by omega

/-- The potential starts below the integer upper approximation used by the blocks. -/
theorem initial_bound (hf : f ≤ 53) (hd : (f : ℝ) - 1 / 256 ≤ 128 * delta z Y) :
    0 < initial f ∧ 2048 * ((z : ℝ) - 2 * Y) ≤ initial f := by
  unfold initial
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  unfold delta at hd
  linarith only [hd]

def slack (z j : ℕ) : ℕ := 3 * coeff z j + 2 * offset z j - 3 * 2 ^ j

def limit (z j : ℕ) : ℕ :=
  if slack z j = 0 then 0 else
    (8192 * slack z j + coeff z j) / (256 * coeff z j) + 1

def firstTable (z : ℕ) : ℕ → ℕ
  | 0 => 54
  | n + 1 => min (firstTable z n) (limit z (n + 1))

private theorem limit_pass (hs : Survives z Y J) (hd : (f : ℝ) - 1 / 256 ≤ 128 * delta z Y)
    (hδ : 0 < delta z Y) {j : ℕ} (hj : 0 < j) (hJ : j ≤ J) : f < limit z j := by
  have hp : 0 < (coeff z j : ℝ) := by exact_mod_cast coeff_pos z j
  have hw : 4 * (coeff z j : ℝ) * delta z Y + 3 * 2 ^ j <
      3 * (coeff z j : ℝ) + 2 * (offset z j : ℝ) := by
    unfold delta
    linarith only [hs j hj hJ]
  have hnat : 3 * 2 ^ j < 3 * coeff z j + 2 * offset z j := by
    have h : (3 : ℝ) * 2 ^ j < 3 * (coeff z j : ℝ) + 2 * (offset z j : ℝ) := by
      linarith only [hw, mul_pos hp hδ]
    exact_mod_cast h
  have hw' : 4 * (coeff z j : ℝ) * delta z Y < slack z j := by
    unfold slack
    rw [Nat.cast_sub hnat.le]
    push_cast
    linarith only [hw]
  have hcalc : (f : ℝ) * (256 * (coeff z j : ℝ)) ≤ 8192 * (slack z j : ℝ) + coeff z j := by
    linarith only [hw', mul_le_mul_of_nonneg_right hd hp.le]
  have hpos : 0 < slack z j := Nat.sub_pos_of_lt hnat
  rw [limit, ite_eq_right hpos.ne', Nat.lt_succ_iff]
  have hcoeff := coeff_pos z j
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by exact_mod_cast hcalc)

/-- All prefix inequalities transfer to the low L bits, with the same f. -/
theorem first_pass (he : Eligible z Y J) (hL : L ≤ J) (hf : f ≤ 53)
    (hd : (f : ℝ) - 1 / 256 ≤ 128 * delta z Y) :
    f < firstTable (z % 2 ^ L) L := by
  have hall : ∀ t ≤ L, f < firstTable (z % 2 ^ L) t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.lt_succ_of_le hf
    | succ t ih =>
      intro ht
      rw [firstTable, lt_min_iff]
      refine ⟨ih (by omega), ?_⟩
      have h := limit_pass he.2.2.2.2 hd he.2.2.1 (Nat.succ_pos t) (ht.trans hL)
      obtain ⟨h₁, h₂⟩ := residue z L (t + 1) ht
      unfold limit slack at h ⊢
      rw [h₁, h₂] at h
      exact h
  exact hall L le_rfl

/-- The address uses only the low L-2 bits of floor(U/2). -/
theorem addressed_pass (he : Eligible z Y J) (hu : Encloses Y U)
    (hL : 2 ≤ L) (hJ : L ≤ J) :
    digit (scaled U) <
      firstTable (4 * (scaled U / 256 % 2 ^ (L - 2)) + 3) L := by
  obtain ⟨_, hbyte, hz, hd, _⟩ := rounded he hu
  have hf : digit (scaled U) ≤ 53 := by unfold digit; omega
  have h := first_pass he hJ hf hd
  rw [← hz, decode, first_index _ _ hL] at h
  exact h

#print axioms rounded
#print axioms no_adjacent
#print axioms initial_bound
#print axioms addressed_pass
end Winding.Shift
