import ProductPieces

/-!
# The 54 device shifts and the projected 16-step history filter

The byte and the six preliminary bits come from different shifted words.
All 16,384 certified entries are tested by the kernel against the two masks
and the first local threshold.
-/
namespace Winding.SlopeProducts.Admission
open Shift History Slope Finset

/-- The device prefilter read at bits d+1 through d+6 of the whole part. -/
def projected (r : ℕ) : Bool :=
  let a := r.testBit 0
  let b := r.testBit 1
  let c := r.testBit 2
  let d := r.testBit 3
  let e := r.testBit 4
  let f := r.testBit 5
  let w := (b && (d || c)) || (a && !(b || c))
  let v := (c && !d && e && (a || f)) || (!c && !d && !e && f) ||
    (!a && c && d && !e) || (d && !e && !f && !(a && b && !c))
  w && !v

def testHead (i : ℕ) : Bool :=
  let h := Eval.head.get i
  h == 0 || (projected (i%64) && keep8 (i%64) && decide (h ≤ 54) &&
    decide (local12 ((4*i+3)%4096) ≤ initial (h-1)))

def allHeads (i : ℕ) : ℕ → Bool
  | 0 => testHead i
  | k+1 => allHeads i k && allHeads (i+2^k) k

private theorem checked {i k : ℕ} (h : allHeads i k = true) :
    ∀ a, i ≤ a → a < i+2^k → testHead a = true := by
  induction k generalizing i with
  | zero =>
    intro a ha ha'
    have : a = i := by omega
    exact this.symm ▸ (show testHead i = true from h)
  | succ k ih =>
    rw [allHeads,Bool.and_eq_true] at h
    intro a ha ha'
    rw [pow_succ] at ha'
    by_cases hmid : a < i+2^k
    · exact ih h.1 a ha hmid
    exact ih h.2 a (by omega) (by omega)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem head_table : allHeads 0 14 = true := by decide +kernel

theorem positive {i f : ℕ} (hi : i < 16384) (hf : f < Eval.head.get i) :
    projected (i%64) = true ∧ keep8 (i%64) = true ∧ f ≤ 53 ∧
      local12 ((4*i+3)%4096) ≤ initial f := by
  have h := checked head_table i (Nat.zero_le _) hi
  simp only [testHead,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hp,hk⟩,hu⟩,hl⟩
  · omega
  refine ⟨hp,hk,by omega,hl.trans ?_⟩
  unfold initial
  omega

/-- The acceptance of a fee by the history front already entails all
three preliminary tests, including the first local price check. -/
theorem front {m : ℕ} (hf : digit m < Eval.head.get (address m 16)) :
    projected (m/256%64) = true ∧ keep8 (m/256%64) = true ∧ digit m ≤ 53 ∧
      local12 (decode m%4096) ≤ initial (digit m) := by
  have hi : address m 16 < 16384 := Nat.mod_lt _ (by decide)
  have h := positive hi hf
  have h₁ : address m 16 % 64 = m/256%64 := by
    unfold address
    omega
  have h₂ : (4 * address m 16 + 3)%4096 = decode m%4096 := by
    unfold address decode
    omega
  rwa [h₁,h₂] at h

private theorem read_low {u a k : ℕ} (hs : a+k ≤ 64) :
    u%2^64/2^a%2^k = u/2^a%2^k := by
  have hd : 2^a * 2^k ∣ (2:ℕ)^64 := by rw [← pow_add]; exact pow_dvd_pow 2 hs
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd u hd,Nat.mod_mul_right_div_self]

theorem packed {u b : ℕ} (hf : 47 ≤ b) (hb : b < 101) :
    let d := 100-b
    let t := u/2^20
    let y := u/2^27
    let m := sample u b
    d < 54 ∧ (t%2^64/2^d)%256 = m%256 ∧
       (y%2^64/2^(d+1))%64 = m/256%64 ∧
       y/2^(d+1) = m/256 ∧ (y/2^(d+1))%16384 = address m 16 := by
  intro d t y m
  have hd : d < 54 := by unfold d; omega
  have hm : m = t/2^d := by
    unfold m t sample
    rw [Nat.div_div_eq_div_mul,← pow_add,show 20+d = 120-b by unfold d; omega]
  have hy : y/2^(d+1) = m/256 := by
    unfold y m sample
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (256:ℕ) = 2^8 by decide,
      ← pow_add,← pow_add,show 27+(d+1) = 120-b+8 by unfold d; omega]
  refine ⟨hd,?_,?_,hy,?_⟩
  · rw [hm]
    exact read_low (k := 8) (by omega)
  · rw [← hy]
    exact read_low (k := 6) (by omega)
  rw [hy]
  rfl

def tickets (t : ℕ) : Finset ℕ :=
  (range 54).filter fun d => mask15 (t / 2 ^ d % 256)

private theorem separate {t d : ℕ} (hd : d ∈ tickets t) : d+1 ∉ tickets t := by
  intro he
  have h₁ := (mask15_table ⟨_,Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp hd).2
  have h₂ := (mask15_table ⟨_,Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp he).2
  have h := no_adjacent h₁.1 h₁.2
  change 96 ≤ t/2^(d+1)%256 ∧ t/2^(d+1)%256 ≤ 149 at h₂
  rw [pow_succ,← Nat.div_div_eq_div_mul] at h₂
  exact h.elim (fun h' => h'.not_ge h₂.1) (fun h' => h'.not_ge h₂.2)

theorem capacity (t : ℕ) : (tickets t).card ≤ 27 := by
  change (tickets t).card ≤ (range 27).card
  apply Finset.card_le_card_of_injOn (fun d => d/2)
  · intro d hd
    have h := mem_range.mp (mem_filter.mp hd).1
    exact mem_range.mpr (show d/2 < 27 by omega)
  · intro i hi j hj he
    change i/2 = j/2 at he
    rcases (show i = j ∨ i+1 = j ∨ j+1 = i by omega) with h | h | h
    · exact h
    · exact (separate hi (h.symm ▸ hj)).elim
    · exact (separate hj (h.symm ▸ hi)).elim

theorem pack_preview {u b : ℕ} (hu : u < 2^128) (hb : b < 101)
    (hf : digit (sample u b) < Eval.head.get (address (sample u b) 16)) :
    let m := sample u b
    let p := decode m + digit m * 2^122
    decode m < 2^102 ∧ p < 2^128 ∧ p/2^122 = digit m ∧ p%2^122 = decode m := by
  intro m p
  have h₁ := (front hf).2.2.1
  have he : u / 2^(120-b) < 2^108 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add]
    exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold p m decode sample
  unfold sample at h₁
  omega

/-- Number of ones after complementing the odd bit of each adjacent bit pair.
There are 32 pairs per limb. -/
def popNeg (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x%2 + (1 - x/2%2) + popNeg (x/4) k

private theorem pop_mod {x k : ℕ} (hx : x < 4^k) :
    popNeg x k % 3 = (x+k)%3 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    rw [this]
    decide
  | succ k ih =>
    rw [pow_succ] at hx
    have h := ih (x := x/4) (by omega)
    have h₂ : x/2/2 = x/4 := by rw [Nat.div_div_eq_div_mul]
    rw [popNeg]
    omega

def rem3 (y : ℕ) : ℕ :=
  (popNeg (y%2^64) 32 + popNeg (y/2^64) 32 + 2)%3

theorem residue3 {y : ℕ} (hy : y < 2^128) : rem3 y = y%3 := by
  have hl := pop_mod (k := 32) (x := y%2^64) (by omega)
  have hh := pop_mod (k := 32) (x := y/2^64) (by omega)
  unfold rem3
  omega

/-- The subtraction and product in the low limb are both modulo 2^64. -/
def quotient (y : ℕ) : ℕ :=
  ((y%2^64 + 2^64 - rem3 y) * 12297829382473034411)%2^64

theorem quotient_low {y : ℕ} (hy : y < 2^128) :
    quotient y = y/3%2^64 := by
  unfold quotient
  rw [residue3 hy]
  have he : (y%2^64 + 2^64 - y%3)%2^64 = (y/3*3)%2^64 := by omega
  rw [Nat.mul_mod,he,← Nat.mul_mod,Nat.mul_assoc,
    show (3:ℕ)*12297829382473034411 = 1+2^64*2 by decide,
    Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (y/3) (2^64),
    Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Bits j and j+1 of the low-limb XOR, with bit j of the quotient
included in the second XOR. Natural-number addition mod 2 is bit XOR. -/
def unitBits (y d : ℕ) : Prop :=
  let l := y%2^64/2^(d+1)%4
  let q := quotient y/2^(d+1)%4
  l%2 ≠ q%2 ∨ (l/2 + q/2 + q%2)%2 ≠ 0

private theorem unit_table : ∀ t : Fin 12,
    let l := t.val%4
    let q := t.val/3%4
    (l%2 ≠ q%2 ∨ (l/2 + q/2 + q%2)%2 ≠ 0) ↔ t.val%3 ≠ 0 := by
  decide +kernel

private theorem unit_value (x : ℕ) :
    let l := x%4
    let q := x/3%4
    (l%2 ≠ q%2 ∨ (l/2 + q/2 + q%2)%2 ≠ 0) ↔ (4*x+3)%3 ≠ 0 := by
  have h := unit_table ⟨x%12,Nat.mod_lt _ (by decide)⟩
  have he : x%12/3 = x/3%4 := Nat.mod_mul_right_div_self x 3 4
  have hm : (4*x+3)%3 = x%3 := by omega
  dsimp only at h ⊢
  rw [Nat.mod_mod_of_dvd x (by decide : 4 ∣ 12),he,Nat.mod_mod,
    Nat.mod_mod_of_dvd x (by decide : 3 ∣ 12)] at h
  rwa [hm]

theorem unit_bits {y d : ℕ} (hy : y < 2^128) (hd : d < 54) :
    unitBits y d ↔ (4*(y/2^(d+1))+3)%3 ≠ 0 := by
  have hl := read_low (u := y) (a := d+1) (k := 2) (by omega)
  have hq := read_low (u := y/3) (a := d+1) (k := 2) (by omega)
  have he : y/3/2^(d+1) = y/2^(d+1)/3 := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]
  rw [show (2:ℕ)^2 = 4 by decide] at hl hq
  unfold unitBits
  rw [quotient_low hy,hl,hq,he]
  exact unit_value _

def filters (u d : ℕ) : Prop :=
  let y := u/2^27
  let fee := (u/2^20%2^64/2^d)%256
  let r := y/2^(d+1)
  mask15 fee = true ∧ projected (y%2^64/2^(d+1)%64) = true ∧
    fee-96 < Eval.head.get (r%16384) ∧ unitBits y d

theorem filters_iff {u b : ℕ} (hu : u < 2^128) (hf : 47 ≤ b) (hb : b < 101) :
    filters u (100-b) ↔
      let m := sample u b
      mask15 (m%256) = true ∧ keep8 (m/256%64) = true ∧
        digit m < Eval.head.get (address m 16) ∧ decode m % 3 ≠ 0 := by
  obtain ⟨hd,ht,hr,hy,ha⟩ := packed (u := u) hf hb
  have hu' : u/2^27 < 2^128 := by omega
  dsimp only [filters]
  rw [unit_bits hu' hd,ht,hr,ha,hy]
  constructor
  · rintro ⟨h₁,_,h₂,h₃⟩
    exact ⟨h₁,(front h₂).2.1,h₂,h₃⟩
  rintro ⟨h₁,_,h₂,h₃⟩
  exact ⟨h₁,(front h₂).1,h₂,h₃⟩

#print axioms head_table
#print axioms positive
#print axioms front
#print axioms packed
#print axioms capacity
#print axioms pack_preview
#print axioms residue3
#print axioms quotient_low
#print axioms unit_bits
#print axioms filters_iff
end Winding.SlopeProducts.Admission
