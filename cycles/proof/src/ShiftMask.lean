import ShiftBlocks

/-!
# Bit selection and transfer to the rounded candidate list

These Boolean functions spell out the per-lane predicates of the byte
and eight-prefix masks. Both truth tables are checked in the kernel.
-/

namespace Winding.Shift

def mask15 (v : ℕ) : Bool :=
  let bit := v.testBit
  let b := bit 3 || (bit 2 && bit 1)
  let d := bit 5 || (bit 4 && b)
  (!bit 7 && bit 6 && bit 5) || (bit 7 && !(bit 6 || d))

def keep8 (r : ℕ) : Bool :=
  let a := r.testBit 0
  let b := r.testBit 1
  let c := r.testBit 2
  let d := r.testBit 3
  let e := r.testBit 4
  let f := r.testBit 5
  let keep6 := (a && !c) || (b && c) || (d && (a || b))
  keep6 && (d || c || e || !(f || b)) && (!d || a || e || f) &&
    (!d || b || !c || !e || f)

set_option maxHeartbeats 1500000 in
theorem mask15_table : ∀ v : Fin 256, mask15 v.val = true ↔ 96 ≤ v.val ∧ v.val ≤ 149 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem keep8_table : ∀ r : Fin 64, keep8 r.val = true ↔ 0 < firstTable (4 * r.val + 3) 8 := by
  decide +kernel

/-- All filters before insertion into the return queue. -/
def Pass (m L N : ℕ) : Prop :=
  mask15 (m % 256) = true ∧ keep8 (m / 256 % 64) = true ∧
  digit m < firstTable (4 * (m / 256 % 2 ^ (L - 2)) + 3) L ∧
  decode m % 3 ≠ 0 ∧ DeviceKeep 3072 (decode m) (initial (digit m)) N

theorem pass_of_eligible {z J L N : ℕ} {Y U : ℝ}
    (he : Eligible z Y J) (hu : Encloses Y U)
    (hL : 8 ≤ L) (hl : L ≤ J) (hn : N ≤ 10) (hN : 12 * N ≤ J) :
    decode (scaled U) = z ∧ Pass (scaled U) L N := by
  obtain ⟨hbyte, hbyte', hz, hd, _⟩ := rounded he hu
  have hf : digit (scaled U) ≤ 53 := by unfold digit; omega
  have h₈ := addressed_pass he hu (L := 8) (by decide) (hL.trans hl)
  have hc := credit_initial he.2.2.2.2 hf hd
  refine ⟨hz, (mask15_table ⟨_, Nat.mod_lt _ (by decide)⟩).mpr ⟨hbyte, hbyte'⟩, ?_,
    addressed_pass he hu (by omega) hl, ?_, ?_⟩
  · exact (keep8_table ⟨_, Nat.mod_lt _ (by decide)⟩).mpr
      (lt_of_le_of_lt (Nat.zero_le _) h₈)
  · rw [hz]
    exact he.2.1
  · rw [hz]
    exact device_keep hc hN hn

#print axioms mask15_table
#print axioms keep8_table
#print axioms pass_of_eligible
end Winding.Shift
