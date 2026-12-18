import ProductContinuation
import EightSource

/-! The 41 physical shifts used by the second slope. -/
namespace Winding.SlopeProducts.MixAdmission
open Shift History Slope Finset
open Admission (unit_bits unitBits projected front)
open Continuation (Cursor Transport test staged_iff preview_iff ticket)

private theorem read_low {u a k : ℕ} (hs : a+k ≤ 64) :
    u%2^64/2^a%2^k = u/2^a%2^k := by
  have hd : 2^a * 2^k ∣ (2:ℕ)^64 := by rw [← pow_add]; exact pow_dvd_pow 2 hs
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd u hd,Nat.mod_mul_right_div_self]

theorem packed {u b : ℕ} (hf : 63 ≤ b) (hb : b < 104) :
    let d := 103-b
    let t := u/2^17
    let y := u/2^24
    let m := sample u b
    d < 41 ∧ (t%2^64/2^d)%256 = m%256 ∧
       (y%2^64/2^(d+1))%64 = m/256%64 ∧
       y/2^(d+1) = m/256 ∧ (y/2^(d+1))%16384 = address m 16 := by
  intro d t y m
  have hd : d < 41 := by unfold d; omega
  have hm : m = t/2^d := by
    unfold m t sample
    rw [Nat.div_div_eq_div_mul,← pow_add,show 17+d = 120-b by unfold d; omega]
  have hy : y/2^(d+1) = m/256 := by
    unfold y m sample
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (256:ℕ) = 2^8 by decide,
      ← pow_add,← pow_add,show 24+(d+1) = 120-b+8 by unfold d; omega]
  refine ⟨hd,?_,?_,hy,?_⟩
  · rw [hm]
    exact read_low (k := 8) (by omega)
  · rw [← hy]
    exact read_low (k := 6) (by omega)
  rw [hy]
  rfl

def tickets (t : ℕ) : Finset ℕ :=
  (range 41).filter fun d => mask15 (t / 2 ^ d % 256)

private theorem separate {t d : ℕ} (hd : d ∈ tickets t) : d+1 ∉ tickets t := by
  intro he
  have h₁ := (mask15_table ⟨_,Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp hd).2
  have h₂ := (mask15_table ⟨_,Nat.mod_lt _ (by decide)⟩).mp (mem_filter.mp he).2
  have h := no_adjacent h₁.1 h₁.2
  change 96 ≤ t/2^(d+1)%256 ∧ t/2^(d+1)%256 ≤ 149 at h₂
  rw [pow_succ,← Nat.div_div_eq_div_mul] at h₂
  exact h.elim (fun h' => h'.not_ge h₂.1) (fun h' => h'.not_ge h₂.2)

theorem capacity (t : ℕ) : (tickets t).card ≤ 21 := by
  change (tickets t).card ≤ (range 21).card
  apply Finset.card_le_card_of_injOn (fun d => d/2)
  · intro d hd
    have h := mem_range.mp (mem_filter.mp hd).1
    exact mem_range.mpr (show d/2 < 21 by omega)
  · intro i hi j hj he
    change i/2 = j/2 at he
    rcases (show i = j ∨ i+1 = j ∨ j+1 = i by omega) with h | h | h
    · exact h
    · exact (separate hi (h.symm ▸ hj)).elim
    · exact (separate hj (h.symm ▸ hi)).elim

def filters (u d : ℕ) : Prop :=
  let y := u/2^24
  let fee := (u/2^17%2^64/2^d)%256
  let r := y/2^(d+1)
  mask15 fee = true ∧ projected (y%2^64/2^(d+1)%64) = true ∧
    fee-96 < Eval.head.get (r%16384) ∧ unitBits y d

theorem filters_iff {u b : ℕ} (hu : u < 2^128) (hf : 63 ≤ b) (hb : b < 104) :
    filters u (103-b) ↔
      let m := sample u b
      mask15 (m%256) = true ∧ keep8 (m/256%64) = true ∧
        digit m < Eval.head.get (address m 16) ∧ decode m % 3 ≠ 0 := by
  obtain ⟨hd,ht,hr,hy,ha⟩ := packed (u := u) hf hb
  have hu' : u/2^24 < 2^128 := by omega
  dsimp only [filters]
  rw [unit_bits hu' (show 103-b < 54 by omega),ht,hr,ha,hy]
  constructor
  · rintro ⟨h₁,_,h₂,h₃⟩
    exact ⟨h₁,(front h₂).2.1,h₂,h₃⟩
  rintro ⟨h₁,_,h₂,h₃⟩
  exact ⟨h₁,(front h₂).1,h₂,h₃⟩

def source (u d : ℕ) : Cursor :=
  ⟨4*(u/2^24/2^(d+1))+3,initial ((u/2^17%2^64/2^d)%256-96)⟩

def accepted (e : Transport) (u d : ℕ) : Prop :=
  filters u d ∧ test e d (source u d)

variable {m d u b : ℕ}

theorem source_eq (hf : 63 ≤ b) (hb : b < 104) :
    source u (103-b) = ⟨decode (sample u b), initial (digit (sample u b))⟩ := by
  obtain ⟨_,ht,_,hy,_⟩ := packed (u := u) hf hb
  unfold source
  rw [ht,hy]
  rfl

private theorem test_iff (e : Transport) (hd : d < 41)
    (h : digit m < Eval.head.get (address m 16)) :
    test e d ⟨decode m, initial (digit m)⟩ ↔
      LocalKeep local12 (decode m) (initial (digit m)) 10 := by
  cases e with
  | preview => exact preview_iff _
  | tile lane =>
    have hw : initial (digit m) ≤ 3073 := Nat.sub_le _ _
    exact staged_iff (s := ⟨decode m,initial (digit m)⟩)
      (ticket lane (show d < 54 by omega)).1 hw (front h).2.2.2

/-- Both transports test the same integer predicate for all 41 octaves. -/
theorem accepted_iff (e : Transport) (hu : u < 2^128) (hf : 63 ≤ b) (hb : b < 104) :
    accepted e u (103-b) ↔ LocalPass Eval.head.get local12 (sample u b) 10 := by
  rw [accepted,filters_iff hu hf hb,source_eq hf hb]
  have hd : 103-b < 41 := by omega
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩
    exact ⟨h₁,h₂,h₃,h₄,(test_iff e hd h₃).mp h₅⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,(test_iff e hd h₃).mpr h₅⟩

def Returns (table : ℕ → ℕ) (via : ℕ → Transport) (lo hi : ℕ) : Prop :=
  ∀ z, lo ≤ z → z < hi → ∀ d, d < 41 → accepted (via z) (upper table z) d →
    ∃ j ≤ 100000, shortcut^[j] (source (upper table z) d).x < 2^48

theorem local_cell {table : ℕ → ℕ} {via : ℕ → Transport} {z lo hi : ℕ}
    (hr : Returns table via lo hi) (hl : lo ≤ z) (hh : z < hi)
    (hu : upper table z < 2^128) (hf : 63 ≤ b) (hb : b < 104) :
    LocalCell Eval.head.get local12 (sample (upper table z) b) := by
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have h := (accepted_iff (via z) hu hf hb).mpr pass
  obtain ⟨j,hj,hc⟩ := hr z hl hh (103-b) (by omega) h
  rw [source_eq hf hb] at hc
  exact ⟨j,hj,hc⟩

theorem pack_preview8 {u b : ℕ} (hu : u < 2^128) (hb : b < 104)
    (hf : digit (sample u b) < Eval.head.get (address (sample u b) 16)) :
    let m := sample u b
    let p := decode m + digit m * 2^122
    decode m < 2^105 ∧ p < 2^128 ∧ p/2^122 = digit m ∧ p%2^122 = decode m := by
  intro m p
  have h₁ := (front hf).2.2.1
  have he : u / 2^(120-b) < 2^111 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add]
    exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold p m decode sample
  unfold sample at h₁
  omega

#print axioms pack_preview8
#print axioms packed
#print axioms capacity
#print axioms filters_iff
#print axioms source_eq
#print axioms accepted_iff
#print axioms local_cell
end Winding.SlopeProducts.MixAdmission
