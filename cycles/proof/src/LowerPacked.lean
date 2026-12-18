import LowerLookup

/-!
# The packed finite scan

The stored factor table determines the same 128-bit numerator used in
the scalar formula. A 64-bit word supplies all 51 bytes. The only
remaining descent calculation concerns the starts retained by the
packed data and eight credit blocks.
-/

namespace Winding.Lower
open Shift

structure Screens where
  options : ℕ → ℕ → ℕ
  penalty : ℕ → ℕ
  front : ℕ → ℕ
  back : ℕ → ℕ

def OptionValid (T : Screens) : Prop :=
  ∀ d < 15, T.penalty d = permit d ∧
    ∀ v < 256, ∀ e < slots d,
      Choice d (v / 128 + 8 - e) (v % 128 + 128 * e) →
      bitAt (T.options d v) e

def ScreensValid (T : Screens) (C : Costs) : Prop :=
  OptionValid T ∧ FrontValid T.front ∧ CostsValid C ∧ BackValid C T.back

def whole (u d : ℕ) : ℕ := u / 2 ^ 30 / 2 ^ d
def sampleByte (u d : ℕ) : ℕ := u / 2 ^ 23 % 2 ^ 64 / 2 ^ d % 256

theorem packed_shift {u d : ℕ} (hd : d ≤ 50) :
    whole u d = scaled u d / 128 ∧ sampleByte u d = scaled u d % 256 := by
  have hdiv : 2 ^ d * 256 ∣ (2 : ℕ) ^ 64 := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
    exact pow_dvd_pow 2 (by omega)
  constructor
  · unfold whole scaled
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (128 : ℕ) = 2 ^ 7 by decide,
      ← pow_add, ← pow_add, show 30 + d = 23 + d + 7 by omega]
  · unfold sampleByte scaled
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

private theorem no_underflow {u d e : ℕ} (hu : 2 ^ 127 ≤ u) (hd : d ≤ 50)
    (he : e < slots d) : selectY u d e + e = scaled u d / 128 := by
  have hs : slots d ≤ 7 := by unfold slots; split_ifs <;> decide
  have hh : 7 * 128 ≤ scaled u d := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 23 + d ≤ 73))).trans
        ((by decide : 7 * 128 * 2 ^ 73 ≤ (2 : ℕ) ^ 127).trans hu)
  unfold selectY
  omega

theorem options_pass {T : Screens} {u d e : ℕ}
    (ht : OptionValid T) (hu : 2 ^ 127 ≤ u) (hd : d ≤ 50) (he : e < slots d)
    (hc : Choice d (selectY u d e) (cost u d e)) :
    if d < 15 then bitAt (T.options d (scaled u d % 256)) e
    else scaled u d % 256 = 0 ∨ 128 ≤ scaled u d % 256 ∧ scaled u d % 256 ≤ 170 := by
  have hn := no_underflow hu hd he
  have hs : slots d ≤ 7 := by unfold slots; split_ifs <;> decide
  split
  · rename_i h
    apply (ht d h).2 _ (Nat.mod_lt _ (by decide)) e he
    have hpar : (scaled u d % 256 / 128 + 8 - e) % 2 = selectY u d e % 2 := by omega
    unfold Choice cost at *
    rw [ite_eq_left h] at hc ⊢
    rw [Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 256), hpar]
    exact hc
  · rename_i h
    have he' : e = 0 := by
      simp only [slots, ite_eq_right (show d ≠ 0 by omega), ite_eq_right (show d ≠ 1 by omega),
        ite_eq_right (show d ≠ 2 by omega), ite_eq_right (show d ≠ 3 by omega)] at he
      omega
    rw [Choice, ite_eq_right h] at hc
    unfold cost at hc
    omega

/-- Each slot has a distinct bit in one 64-bit lane. -/
def decode (j : ℕ) : ℕ × ℕ :=
  if 17 ≤ j then (j - 13, 0) else if 15 ≤ j then (3, j - 15)
  else if 12 ≤ j then (2, j - 12) else if 7 ≤ j then (1, j - 7) else (0, j)

private theorem slots_small : ∀ d : Fin 4, ∀ e : Fin (slots d.val),
    lane d.val + e.val < 64 ∧ decode (lane d.val + e.val) = (d.val,e.val) := by
  decide +kernel

theorem slot_bit {d e : ℕ} (hd : d ≤ 50) (he : e < slots d) :
    lane d + e < 64 ∧ decode (lane d + e) = (d,e) := by
  by_cases h : d < 4
  · exact slots_small ⟨d, h⟩ ⟨e, he⟩
  · simp only [slots, lane, ite_eq_right (show d ≠ 0 by omega),
      ite_eq_right (show d ≠ 1 by omega), ite_eq_right (show d ≠ 2 by omega),
      ite_eq_right (show d ≠ 3 by omega)] at he ⊢
    rw [decode, ite_eq_left (by omega), Prod.mk.injEq]
    omega

/-- Low rows test a single byte. High rows test option flags and
the appropriate part of the packed predecessor word. -/
def Packed (T : Screens) (u d e : ℕ) : Prop :=
  let y := whole u d - e
  let z := 2 * y + 1
  let v := sampleByte u d
  let f := v % 128 + 128 * e
  let entry := T.front (y % 2 ^ 15)
  (if d < 15 then
    bitAt (T.options d v) e ∧
    (if d < 4 then bitAt (T.back (whole u d % 3 ^ 13)) (lane d + e)
     else T.back (y % 3 ^ 13) / 2 ^ 24 ≤ d) ∧
    (d = 0 → whole u d ≤ (2 ^ 100 - 4) / 6 + 6) ∧ entry / 256 ≤ d
   else (v = 0 ∨ 128 ≤ v ∧ v ≤ 170) ∧ z % 3 ≠ 0) ∧
  f + 128 ≤ entry % 256 + (if d < 15 then T.penalty d else 1) ∧
  32 * f ≤ upfront d ∧ DeviceKeep 2048 z (credit d f) 8

theorem packed_pass {T : Screens} {C : Costs} {u d e : ℕ}
    (ht : ScreensValid T C) (hu : 2 ^ 127 ≤ u) (hd : d ≤ 50) (he : e < slots d)
    (hs : Survivor u d e) : Packed T u d e := by
  obtain ⟨valid, hf, hc, hb⟩ := ht
  obtain ⟨⟨hunit, choice, htop, front, past⟩, hw, hv⟩ := hs
  have opt := options_pass valid hu hd he choice
  obtain ⟨hprice, hpeak⟩ := front_pass hf front (fun h => (past h).1)
  have heq : (if d < 15 then T.penalty d else 1) = permit d := by
    split
    · rename_i h; exact (valid d h).1
    · rename_i h; rw [permit, ite_eq_right h]
  unfold Packed
  dsimp only
  rw [(packed_shift hd).1, (packed_shift hd).2,
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 256), heq]
  refine ⟨?_, hprice, hw, hv⟩
  by_cases h : d < 15
  · rw [ite_eq_left h] at opt ⊢
    have ht' := back_pass hc hb h he hunit (past h).2
    rw [BackPass, no_underflow hu hd he] at ht'
    exact ⟨opt, ht', fun heq' => by subst d; exact htop rfl, hpeak h⟩
  · rw [ite_eq_right h] at opt ⊢
    exact ⟨opt, hunit⟩

/-- Numerical certificates on the tables and direct clearance of
the packed survivors. There is no hypothesis about real logarithms,
positive prefixes or periodic orbits. -/
def PackedCheck (A : Factors) (T : Screens) (C : Costs) : Prop :=
  TableValid A ∧ ScreensValid T C ∧
  ∀ r < qn, ∀ d ≤ 50, ∀ e < slots d, Packed T (row A r) d e →
    ∃ t ≤ 100000, shortcut^[t] (2 * (whole (row A r) d - e) + 1) < 2 ^ 48

theorem packed_table {A : Factors} {T : Screens} {C : Costs}
    (h : PackedCheck A T C) : TableCheck A := by
  obtain ⟨ha, ht, hall⟩ := h
  refine ⟨ha, ?_⟩
  intro r hr d hd e he hs
  have hcut := hall r hr d hd e he (packed_pass ht (row_fits ha hr).1 hd he hs)
  rw [(packed_shift hd).1] at hcut
  exact hcut

theorem packed_ordinary {A : Factors} {T : Screens} {C : Costs}
    (hsmall : SmallCheck) (hgrid : PackedCheck A T C)
    {z n : ℕ} (hz : 0 < z) (hn : 0 < n) (hreturn : ordinary^[n] z = z)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2 ^ 100) : z = 1 ∨ z = 2 ∨ z = 4 :=
  table_ordinary hsmall (packed_table hgrid) hz hn hreturn hmax

#print axioms packed_shift
#print axioms options_pass
#print axioms slot_bit
#print axioms packed_pass
#print axioms packed_table
#print axioms packed_ordinary
end Winding.Lower
