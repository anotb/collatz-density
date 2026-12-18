import ProductAdmission

/-!
# Continuation after the moving-grid front

The shortened state has twelve bits for each remaining block. One scanner
previews five blocks before a fresh full test. The other stores the state
after four blocks. Both tests imply the same clearance obligation on the
original integer. Scheduling and execution of a piece are external.
-/
namespace Winding.SlopeProducts.Continuation
open Shift History Slope Admission

structure Cursor where
  x : ℕ
  w : ℕ

def advance (s : Cursor) (n : ℕ) : Cursor :=
  ⟨nextZ s.x % 2^(12*n),nextW s.x s.w⟩

def priced (s : Cursor) : Prop := local12 (s.x%4096) ≤ s.w

/-- At a guard exit the comparison with the 24-bit price is redundant. -/
def Compact (s : Cursor) : ℕ → Prop
  | 0 => True
  | n+1 => 2^43 ≤ s.w ∨ (priced s ∧ Compact (advance s n) n)

variable {x y w n k : ℕ} {s t : Cursor}

private theorem low (h : x%2^(12*(n+1)) = y%2^(12*(n+1))) :
    x%4096 = y%4096 := by
  have hd : 4096 ∣ (2:ℕ)^(12*(n+1)) := pow_dvd_pow 2 (show 12 ≤ 12*(n+1) by omega)
  rw [← Nat.mod_mod_of_dvd x hd,← Nat.mod_mod_of_dvd y hd,h]

private theorem jump (h : x%2^(12*(n+1)) = y%2^(12*(n+1))) :
    nextZ x%2^(12*n) = nextZ y%2^(12*n) := by
  have hl := low h
  have hq : x/4096%2^(12*n) = y/4096%2^(12*n) := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
    rw [show 12*(n+1) = 12 + 12*n by omega,pow_add] at h
    exact congrArg (fun a : ℕ => a/4096) h
  unfold nextZ
  rw [hl,Nat.add_mod,Nat.add_mod (coeff _ _ * (y/4096)),
    Nat.mul_mod,Nat.mul_mod _ (y/4096),hq]

/-- Extra bits from a whole-limb implementation cannot affect the address,
credit or retained state of the next block. -/
theorem limb_step {width : ℕ} (hw : 12*n ≤ width)
    (h : x%2^(12*(n+1)) = y%2^(12*(n+1))) (w : ℕ) :
    x%4096 = y%4096 ∧ nextW x w = nextW y w ∧
    nextZ x%2^width%2^(12*n) = nextZ y%2^(12*n) := by
  have hl := low h
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw)]
  exact ⟨hl,by unfold nextW; rw [hl],jump h⟩

private theorem reduced (h : x%2^(12*(n+1)) = y%2^(12*(n+1))) (hn : n+1 ≤ 10) :
    reducedJump x n % 2^(12*n) = nextZ y % 2^(12*n) := by
  unfold reducedJump
  split
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*n ≤ 64 by omega))]
    apply jump
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*(n+1) ≤ 64 by omega))]
    exact h
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*n ≤ 128 by omega))]
  exact jump h

theorem compact_iff (hn : n ≤ 10) (h : x%2^(12*n) = s.x%2^(12*n)) :
    LocalKeep local12 x s.w n ↔ Compact s n := by
  induction n generalizing x s with
  | zero => exact Iff.rfl
  | succ n ih =>
    have hl := low h
    have hw : nextW x s.w = nextW s.x s.w := by unfold nextW; rw [hl]
    have hh : reducedJump x n % 2^(12*n) = (advance s n).x%2^(12*n) := by
      dsimp only [advance]
      rw [Nat.mod_mod]
      exact reduced h hn
    have hnext := ih (by omega) hh
    change LocalKeep local12 (reducedJump x n) (nextW s.x s.w) n ↔ _ at hnext
    rw [LocalKeep,Compact,hw,hnext,hl]
    unfold priced
    have hlim := (local12_valid (s.x%4096) (Nat.mod_lt _ (by decide))).1
    by_cases hg : 2^43 ≤ s.w
    · have ht : local12 (s.x%4096) ≤ s.w := by omega
      simp only [ht,hg,true_or,and_self]
    simp only [hg,false_or]

private theorem compact_prefix (hkn : k ≤ n)
    (h : s.x%2^(12*k) = t.x%2^(12*k)) (hw : s.w = t.w)
    (hc : Compact s n) : Compact t k := by
  induction k generalizing n s t with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Compact] at hc ⊢
      have hl := low h
      rcases hc with hg | ⟨hp,hr⟩
      · exact Or.inl (hw ▸ hg)
      right
      refine ⟨?_,ih (s := advance s n) (n := n) (by omega) ?_ ?_ hr⟩
      · unfold priced at hp ⊢
        rwa [hl,hw] at hp
      · dsimp only [advance]
        rw [Nat.mod_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 12*k ≤ 12*n by omega))]
        exact jump h
      dsimp only [advance,nextW]
      rw [hl,hw]

def Preview (s : Cursor) : Prop :=
  LocalKeep local12 s.x s.w 5 ∧ LocalKeep local12 s.x s.w 10

theorem preview_iff (s : Cursor) : Preview s ↔ LocalKeep local12 s.x s.w 10 := by
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  apply (compact_iff (s := s) (by decide : 5 ≤ 10) rfl).mpr
  exact compact_prefix (s := s) (by decide : 5 ≤ 10) rfl rfl
    ((compact_iff (s := s) (by decide : 10 ≤ 10) rfl).mp hc)

/-- The first numerator fits 32 bits. For the next two multiplications
the inputs fit 32 bits and their product fits 64 bits. -/
theorem small_numerator (hw : w ≤ 3073) :
    coeff x 12 * w + 2048 * offset x 12 + 4095 < 2^32 := by
  obtain ⟨hp,hc⟩ := word_bounds x 12
  have hm := Nat.mul_le_mul hp hw
  omega

private theorem bound_step (s : Cursor) (n a : ℕ) (h : s.w ≤ a) :
    (advance s n).w ≤ (531441*a+2048*527345+4095)/4096 := by
  obtain ⟨hp,hc⟩ := word_bounds (s.x%4096) 12
  have hm := Nat.mul_le_mul hp h
  dsimp only [advance,nextW]
  omega

theorem early (hw : s.w ≤ 3073) :
    let a := advance s 9
    let b := advance a 8
    let c := advance b 7
    let d := advance c 6
    a.w ≤ 662383 ∧ b.w ≤ 86205442 ∧ c.w ≤ 11185104079 ∧ d.w ≤ 1451226556849 := by
  intro a b c d
  have ha : a.w ≤ 662383 := bound_step s 9 _ hw
  have hb : b.w ≤ 86205442 := bound_step a 8 _ ha
  have hc : c.w ≤ 11185104079 := bound_step b 7 _ hb
  exact ⟨ha,hb,hc,bound_step c 6 _ hc⟩

def pack (s : Cursor) (label : ℕ) : ℕ :=
  s.x + 2^72 * (s.w + 2^43 * label)

def unpack (p : ℕ) : Cursor := ⟨p%2^72,p/2^72%2^43⟩

theorem roundtrip {label : ℕ} (hx : s.x < 2^72) (hw : s.w < 2^43) (hl : label < 2^13) :
    pack s label < 2^128 ∧ unpack (pack s label) = s ∧ pack s label / 2^115 = label := by
  cases s with
  | mk x w =>
    dsimp only [pack,unpack] at *
    refine ⟨by omega,?_,by omega⟩
    congr 1 <;> omega

def Staged (s : Cursor) (label : ℕ) : Prop :=
  let a := advance s 9
  let b := advance a 8
  let c := advance b 7
  let d := advance c 6
  let packedState := pack d label
  let restored := unpack packedState
  priced a ∧ priced b ∧ priced c ∧ packedState < 2^128 ∧
    packedState / 2^115 = label ∧ priced restored ∧ Compact (advance restored 5) 5

theorem staged_iff {label : ℕ} (hl : label < 2^13) (hw : s.w ≤ 3073) (hp : priced s) :
    Staged s label ↔ LocalKeep local12 s.x s.w 10 := by
  rw [compact_iff (s := s) (by decide : 10 ≤ 10) rfl]
  let a := advance s 9
  let b := advance a 8
  let c := advance b 7
  let d := advance c 6
  obtain ⟨ha,hb,hc,hd⟩ := early hw
  have h₀ : ¬2^43 ≤ s.w := by omega
  have h₁ : ¬2^43 ≤ a.w := by unfold a; omega
  have h₂ : ¬2^43 ≤ b.w := by unfold b a; omega
  have h₃ : ¬2^43 ≤ c.w := by unfold c b a; omega
  have h₄ : ¬2^43 ≤ d.w := by unfold d c b a; omega
  have hx : d.x < 2^72 := Nat.mod_lt _ (by decide)
  obtain ⟨hs,he,ht⟩ := roundtrip hx (lt_of_not_ge h₄) hl
  change (priced a ∧ priced b ∧ priced c ∧ pack d label < 2^128 ∧
    pack d label / 2^115 = label ∧ priced (unpack (pack d label)) ∧
      Compact (advance (unpack (pack d label)) 5) 5) ↔ _
  rw [he]
  conv_rhs => rw [Compact,Compact,Compact,Compact,Compact]
  unfold a at h₁
  unfold b a at h₂
  unfold c b a at h₃
  unfold d c b a at h₄
  simp only [h₀,h₁,h₂,h₃,h₄,hs,ht,hp,false_or,true_and]
  rfl

inductive Transport where
  | preview
  | tile (lane : Fin 128)

def source (u d : ℕ) : Cursor :=
  ⟨4*(u/2^27/2^(d+1))+3,initial ((u/2^20%2^64/2^d)%256-96)⟩

def test (e : Transport) (d : ℕ) (s : Cursor) : Prop :=
  match e with
  | .preview => Preview s
  | .tile lane => Staged s (64*lane.val + d)

def accepted (e : Transport) (u d : ℕ) : Prop :=
  filters u d ∧ test e d (source u d)

variable {m d u b : ℕ}

theorem source_eq (hf : 47 ≤ b) (hb : b < 101) :
    source u (100-b) = ⟨decode (sample u b), initial (digit (sample u b))⟩ := by
  obtain ⟨_,ht,_,hy,_⟩ := packed (u := u) hf hb
  unfold source
  rw [ht,hy]
  rfl

theorem ticket (lane : Fin 128) (hd : d < 54) :
    64*lane.val + d < 2^13 ∧ (64*lane.val + d)/64 = lane.val ∧
      (64*lane.val + d)%64 = d := by
  omega

private theorem test_iff (e : Transport) (hd : d < 54)
    (h : digit m < Eval.head.get (address m 16)) :
    test e d ⟨decode m, initial (digit m)⟩ ↔
      LocalKeep local12 (decode m) (initial (digit m)) 10 := by
  cases e with
  | preview => exact preview_iff _
  | tile lane =>
    have hw : initial (digit m) ≤ 3073 := Nat.sub_le _ _
    exact staged_iff (s := ⟨decode m,initial (digit m)⟩)
      (ticket lane hd).1 hw (front h).2.2.2

/-- Both transports test the same integer predicate for all 54 octaves. -/
theorem accepted_iff (e : Transport) (hu : u < 2^128) (hf : 47 ≤ b) (hb : b < 101) :
    accepted e u (100-b) ↔ LocalPass Eval.head.get local12 (sample u b) 10 := by
  rw [accepted,filters_iff hu hf hb,source_eq hf hb]
  have hd : 100-b < 54 := by omega
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩
    exact ⟨h₁,h₂,h₃,h₄,(test_iff e hd h₃).mp h₅⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,(test_iff e hd h₃).mpr h₅⟩

/-- The external obligation is descent of each accepted original start.
The transport and lane may vary between rows. -/
def Returns (T : ℕ → ℕ) (e : ℕ → Transport) (lo hi : ℕ) : Prop :=
  ∀ z, lo ≤ z → z < hi → ∀ j < 54,
    accepted (e z) (upper T z) j →
      ∃ t ≤ 100000, shortcut^[t] (source (upper T z) j).x < 2^48

theorem original_piece {T : ℕ → ℕ} {e : ℕ → Transport} {lo hi : ℕ}
    (ht : Factors T) (hh : hi ≤ Slope.count) (hr : Returns T e lo hi) :
    Pieces.ReturnedPiece T (Pieces.prices lo hi) := by
  apply Pieces.price_receipt hh
  intro z hl hz b hf hb m hc
  have hu := (row_mantissa ht (hz.trans_le hh)).1
  have ha := (accepted_iff (e z) hu hf hb).mpr hc
  obtain ⟨t,ht',he⟩ := hr z hl hz (100-b) (by omega) ha
  rw [source_eq hf hb] at he
  exact ⟨t,ht',he⟩

#print axioms limb_step
#print axioms compact_iff
#print axioms preview_iff
#print axioms small_numerator
#print axioms early
#print axioms roundtrip
#print axioms staged_iff
#print axioms source_eq
#print axioms ticket
#print axioms accepted_iff
#print axioms original_piece
end Winding.SlopeProducts.Continuation
