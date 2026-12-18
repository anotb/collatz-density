import EightAdmission

/-! The optional second price, compressed threshold, and up to 256 row owners. -/
namespace Winding.SlopeProducts.MixFront
open Shift History Slope Finset
open Continuation (Cursor advance early limb_step pack)

variable {m u b i j p c f need : ℕ}

/-- A table lookup may skip a fee only if the history or the next price fails. -/
def feeLimit (p c need : ℕ) :=
  let cap := 3073*p + 2048*c + 4095
  let floor := need*4096
  if cap < floor then 0 else (cap-floor)/(32*p)+1

theorem fee_iff (hp : 0 < p) (hf : f ≤ 53) :
    f < feeLimit p c need ↔
      need ≤ (p * initial f + 2048*c + 4095) / 4096 := by
  have he : p * initial f + 2048*c + 4095 + f*(32*p) =
      3073*p + 2048*c + 4095 := by
    have hh : 3073 = initial f + f*32 := by unfold initial; omega
    conv_rhs => rw [hh]
    ring
  rw [Nat.le_div_iff_mul_le (by decide)]
  unfold feeLimit
  dsimp only
  split
  · omega
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
  omega

def needAt (x : ℕ) := local12 (nextZ x%4096)
def exactFee (i : ℕ) :=
  let x := 4*i+3
  let r := x % 4096
  min (Eval.head.get (i%16384)) (feeLimit (coeff r 12) (offset r 12) (needAt x))

theorem second_iff (m : ℕ) :
    digit m < exactFee (address m 24) ↔
      digit m < Eval.head.get (address m 16) ∧
      needAt (decode m) ≤ nextW (decode m) (initial (digit m)) := by
  let x := 4*address m 24+3
  have hh : address m 24 % 16384 = address m 16 := by unfold address; omega
  have hx : x%2^(12*(1+1)) = decode m%2^(12*(1+1)) := by
    unfold x address decode
    omega
  obtain ⟨ha,hw,hj⟩ := limb_step (n := 1) le_rfl hx (initial (digit m))
  rw [Nat.mod_mod] at hj
  have hnext : needAt x = needAt (decode m) := congrArg local12 hj
  unfold exactFee
  dsimp only
  rw [lt_min_iff,hh]
  refine and_congr_right fun hf => ?_
  change digit m < feeLimit (coeff (x%4096) 12) (offset (x%4096) 12) (needAt x) ↔ _
  rw [fee_iff (coeff_pos _ _) (Admission.front hf).2.2.1, hnext, ← hw]
  rfl

theorem threshold (i : ℕ) :
    exactFee i ≤ Eval.head.get (i%16384) := min_le_left _ _

/-- The compressed lookup keeps a bit per high nibble and the maximum cost
among completions at the same low 18 bits. -/
def compressedFee (i : ℕ) :=
  if exactFee i = 0 then 0
  else (range 16).sup fun h => exactFee (i%2^18 + h*2^18)

theorem compression (hi : i < 2^22) :
    exactFee i ≤ compressedFee i ∧ compressedFee i ≤ Eval.head.get (i%16384) := by
  unfold compressedFee
  split
  · omega
  constructor
  · have hj : i/2^18 ∈ range 16 := mem_range.mpr (by omega)
    have h := le_sup (f := fun k => exactFee (i%2^18+k*2^18)) hj
    rw [show i%2^18+i/2^18*2^18=i by omega] at h
    exact h
  apply Finset.sup_le
  intro h _
  have ht := threshold (i%2^18+h*2^18)
  rw [show (i%2^18+h*2^18)%16384 = i%16384 by omega] at ht
  exact ht

/-- Both exact and compressed accelerator tables respect the original history
and include every fee that can survive two checks. -/
def ValidLookup (limit : ℕ → ℕ) : Prop :=
  ∀ i < 2^22, exactFee i ≤ limit i ∧ limit i ≤ Eval.head.get (i%16384)

theorem valid_exact : ValidLookup exactFee :=
  fun i _ => ⟨le_rfl,threshold i⟩
theorem valid_compressed : ValidLookup compressedFee :=
  fun _ hi => compression hi

private theorem second_price {x w : ℕ} (hw : w ≤ 3073) (hk : LocalKeep local12 x w 10) :
    needAt x ≤ nextW x w := by
  rw [show (10:ℕ)=9+1 by decide,LocalKeep] at hk
  have hg : ¬2^43 ≤ w := by omega
  have h := hk.2.resolve_left hg
  rw [show (9:ℕ)=8+1 by decide,LocalKeep] at h
  have h' := h.1
  rw [show reducedJump x 9 % 4096 = nextZ x%4096 by
    rw [reducedJump,ite_eq_right (by decide),Nat.mod_mod_of_dvd _ (by decide)]] at h'
  exact h'

def quick (limit : ℕ → ℕ) (e : Continuation.Transport) (u d : ℕ) : Prop :=
  let y := u/2^24
  let m := u/2^17/2^d
  mask15 (m%256) = true ∧ Admission.projected (y%2^64/2^(d+1)%64) = true ∧
    digit m < limit (address m 24) ∧ Admission.unitBits y d ∧
    Continuation.test e d (MixAdmission.source u d)

theorem quick_iff {limit : ℕ → ℕ} (hl : ValidLookup limit) (e : Continuation.Transport)
    (hu : u < 2^128) (hf : 63 ≤ b) (hb : b < 104) :
    quick limit e u (103-b) ↔ MixAdmission.accepted e u (103-b) := by
  let m := sample u b
  have hm : u/2^17/2^(103-b) = m := by
    unfold m sample
    rw [Nat.div_div_eq_div_mul,← pow_add,show 17+(103-b)=120-b by omega]
  have hl' := hl (address m 24) (Nat.mod_lt _ (by decide))
  have hi : address m 24 % 16384 = address m 16 := by unfold address; omega
  rw [hi] at hl'
  obtain ⟨_,ht,_,_,ha⟩ := MixAdmission.packed (u := u) hf hb
  unfold quick
  dsimp only
  rw [hm]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨?_,h₅⟩
    dsimp only [MixAdmission.filters]
    rw [ht,ha]
    exact ⟨h₁,h₂,h₃.trans_le hl'.2,h₄⟩
  intro h
  obtain ⟨_,_,hh,_,hk⟩ := (MixAdmission.accepted_iff e hu hf hb).mp h
  have hlim := (second_iff m).mpr ⟨hh,second_price (Nat.sub_le _ _) hk⟩
  obtain ⟨h₁,h₂,_,h₄⟩ := h.1
  rw [ht] at h₁
  exact ⟨h₁,h₂,hlim.trans_le hl'.1,h₄,h.2⟩

/-- Read the 8-bit fee followed by the 22-bit address. At shifts from 32
onward these bits are read from the second, overlapping word. -/
def probe (u d : ℕ) :=
  if d < 32 then u/2^17%2^64/2^d%2^32 else u/2^24%2^64/2^25/2^(d-32)%2^32

private theorem read_low {a : ℕ} (hs : a+30 ≤ 64) :
    u%2^64/2^a%2^30 = u/2^a%2^30 := by
  have hd : 2^a * 2^30 ∣ (2:ℕ)^64 := by rw [← pow_add]; exact pow_dvd_pow 2 hs
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd u hd,Nat.mod_mul_right_div_self]

theorem probe_fields (u : ℕ) {d : ℕ} (hd : d < 41) :
    let m := u/2^17/2^d
    probe u d % 256 = m % 256 ∧ probe u d / 256 % 2^22 = address m 24 := by
  intro m
  have he : probe u d%2^30 = m%2^30 := by
    unfold probe m
    split
    · rw [Nat.mod_mod_of_dvd _ (by decide),read_low (by omega)]
    rw [Nat.mod_mod_of_dvd _ (by decide),Nat.div_div_eq_div_mul,← pow_add,
      read_low (by omega),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,← pow_add,
      show 24+(25+(d-32))=17+d by omega]
  unfold address
  omega

theorem compressed_slot (hi : i < 2^22) :
    let a := (i%16384)*16 + i/16384%16
    let h := i/2^18
    a < 2^18 ∧ 16+h < 32 ∧ a/16 + a%16*16384 = i%2^18 ∧
      i%2^18 + h*2^18 = i := by
  dsimp only
  have h : i/16384/16=i/2^18 := Nat.div_div_eq_div_mul _ _ _
  omega

theorem owner {v d : ℕ} (hv : v < 256) (hd : d < 41) :
    let t := 64*v+d
    t < 2^14 ∧ t/64 = v ∧ t%64 = d ∧ t%8192 = 64*(v%128)+d := by
  dsimp only
  omega

/-- The extra owner field occupies bits 113 and 114, vacated by the
stronger fourth-block credit estimate. -/
def attach (s : Cursor) (t : ℕ) :=
  pack s (t%8192) + 2^113*(t/8192)

def recover (v : ℕ) : Cursor := ⟨v%2^72,v/2^72%2^41⟩

def ownerId (v : ℕ) := v/2^115 + (v/2^113%4)*8192

theorem roundtrip {s : Cursor} {t : ℕ}
    (hx : s.x < 2^72) (hw : s.w < 2^41) (ht : t < 2^15) :
    pack s (t%8192)/2^113%4 = 0 ∧
    attach s t < 2^128 ∧ recover (attach s t) = s ∧ ownerId (attach s t) = t := by
  cases s with
  | mk x w =>
    have hd : attach ⟨x,w⟩ t/2^113/4=attach ⟨x,w⟩ t/2^115 :=
      Nat.div_div_eq_div_mul _ _ _
    dsimp only [attach,pack,recover,ownerId] at *
    refine ⟨by omega,by omega,?_,by omega⟩
    congr 1 <;> omega

theorem packed_four {s : Cursor} {t : ℕ} (hw : s.w ≤ 3073) (ht : t < 2^15) :
    let a := advance s 9
    let b := advance a 8
    let c := advance b 7
    let d := advance c 6
    pack d (t%8192)/2^113%4 = 0 ∧
    attach d t < 2^128 ∧ recover (attach d t) = d ∧ ownerId (attach d t) = t := by
  intro a b c d
  have hx : d.x < 2^72 := Nat.mod_lt _ (by decide)
  have hd : d.w ≤ 1451226556849 := (early hw).2.2.2
  exact roundtrip hx (by omega) ht

#print axioms fee_iff
#print axioms second_iff
#print axioms threshold
#print axioms compression
#print axioms valid_exact
#print axioms valid_compressed
#print axioms quick_iff
#print axioms probe_fields
#print axioms compressed_slot
#print axioms owner
#print axioms roundtrip
#print axioms packed_four

end Winding.SlopeProducts.MixFront
