import SlopeGrid

/-!
# Directed integer intervals for the three moving-grid columns

The seven nontrivial seed bounds are certified by squaring the candidate
endpoints. The exact phase doubles modulo R8. At the last phase the
universal bounds 1 and 2 suffice. No decimal logarithm is used.
-/
namespace Winding.SlopeProducts.Mix
open Shift

abbrev R8 : ℕ := 224512274978537352817333118609
abbrev A8 : ℕ := 355843536792578423977756159879

abbrev S : ℕ := 2^256
abbrev Bin : ℕ := 2^129

structure Box where
  r : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def target (r : ℕ) : ℝ := (S:ℝ)*grid R8 r

def Valid (u : Box) : Prop :=
  u.r < R8 ∧ (u.lo:ℝ) ≤ target u.r ∧ target u.r ≤ u.hi

def scale (r s : ℕ) : ℕ := if r+s < R8 then S else 2*S
def up (a b : ℕ) : ℕ := (a+b-1)/b

def square (u : Box) : Box :=
  let d := scale u.r u.r
  ⟨(u.r+u.r)%R8,up (u.lo*u.lo) d,u.hi*u.hi/d⟩

def broad (u : Box) : Bool := decide (u.lo ≤ S) && decide (2*S ≤ u.hi)

def rootTest (u : Box) : ℕ → Bool
  | 0 => broad u
  | k+1 => rootTest (square u) k

def advance (u v : Box) : Box :=
  let d := scale u.r v.r
  ⟨(u.r+v.r)%R8,u.lo*v.lo/d,up (u.hi*v.hi) d⟩

def digit (u : Box) : ℕ := u.lo/Bin
def narrow (u : Box) : Bool := decide (u.hi < (digit u+1)*Bin)

variable {r s n a b : ℕ} {u v : Box}

private theorem up_mul (a : ℕ) (h : 0 < b) : a ≤ up a b * b := by
  have hl := Nat.mod_lt (a+b-1) h
  have he := Nat.mod_add_div (a+b-1) b
  unfold up
  rw [Nat.mul_comm]
  omega

private theorem scale_pos (r s : ℕ) : 0 < scale r s := by
  unfold scale
  split <;> decide

private theorem target_pos (r : ℕ) : 0 < target r :=
  mul_pos (by unfold S; positivity) (grid_pos _ _)

private theorem coarse (hr : r < R8) : (S:ℝ) ≤ target r ∧ target r ≤ 2*(S:ℝ) := by
  have hq : 0 < (R8:ℤ) := by decide
  have hs : 0 < (S:ℝ) := by unfold S; positivity
  have hl := grid_mono hq (show (0:ℤ) ≤ r by positivity)
  have hh := grid_mono hq (show (r:ℤ) ≤ R8 by exact_mod_cast hr.le)
  rw [grid_q hq] at hh
  rw [show grid R8 0 = 1 by simp [grid]] at hl
  unfold target
  exact ⟨le_mul_of_one_le_right hs.le hl,
    (mul_le_mul_of_nonneg_left hh hs.le).trans_eq (mul_comm _ _)⟩

/-- The factor of two is exactly the carry of the integer residues. -/
theorem target_product (hr : r < R8) (hs : s < R8) :
    target r * target s = target ((r+s)%R8) * scale r s := by
  have h : grid R8 (r+s : ℕ) = grid R8 r * grid R8 s := by
    rw [Int.natCast_add,grid_mul]
  unfold target scale
  by_cases he : r+s < R8
  · rw [ite_eq_left he,Nat.mod_eq_of_lt he,h]
    ring
  have hmod : (r+s)%R8 + R8 = r+s := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by unfold R8 at *; omega)]
    omega
  have h' : grid R8 (r+s : ℕ) = grid R8 ((r+s)%R8 : ℕ) * 2 := by
    conv_lhs => rw [← hmod]
    rw [Int.natCast_add,grid_mul,grid_q (by decide : 0 < (R8:ℤ))]
  rw [ite_eq_right he,← mul_mul_mul_comm,← h,h',Nat.cast_mul]
  push_cast
  ring

private theorem unsquare (hr : u.r < R8) (h : Valid (square u)) : Valid u := by
  let d := scale u.r u.r
  have hd : 0 < d := scale_pos _ _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨_,hl,hh⟩ := h
  have hp := target_pos u.r
  have he : target u.r * target u.r = target (square u).r * d := target_product hr hr
  have h₁ : (u.lo:ℝ)*u.lo ≤ (↑(square u).lo:ℝ)*d := by
    exact_mod_cast up_mul (u.lo*u.lo) hd
  have h₂ : (↑(square u).hi:ℝ)*d ≤ (u.hi:ℝ)*u.hi := by
    exact_mod_cast Nat.div_mul_le_self (u.hi*u.hi) d
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right hl hd'.le)
  have h₄ := (mul_le_mul_of_nonneg_right hh hd'.le).trans h₂
  rw [← he] at h₃ h₄
  refine ⟨hr,?_,?_⟩
  · by_contra! hbad
    exact h₃.not_gt (mul_self_lt_mul_self hp.le hbad)
  by_contra! hbad
  exact h₄.not_gt (mul_self_lt_mul_self (by positivity) hbad)

theorem root_sound (hr : u.r < R8) (h : rootTest u n = true) : Valid u := by
  induction n generalizing u with
  | zero =>
    simp only [rootTest,broad,Bool.and_eq_true,decide_eq_true_eq] at h
    have hl : (u.lo:ℝ) ≤ S := by exact_mod_cast h.1
    have hh : 2*(S:ℝ) ≤ u.hi := by exact_mod_cast h.2
    exact ⟨hr,hl.trans (coarse hr).1,(coarse hr).2.trans hh⟩
  | succ n ih =>
    exact unsquare hr (ih (u := square u) (Nat.mod_lt _ (by decide)) h)

theorem advance_valid (hu : Valid u) (hv : Valid v) : Valid (advance u v) := by
  let d := scale u.r v.r
  have hd : 0 < d := scale_pos _ _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : target u.r * target v.r = target (advance u v).r * d :=
    target_product hu.1 hv.1
  have h₁ : (↑(advance u v).lo:ℝ)*d ≤ (u.lo:ℝ)*v.lo := by
    exact_mod_cast Nat.div_mul_le_self (u.lo*v.lo) d
  have h₂ : (u.hi:ℝ)*v.hi ≤ (↑(advance u v).hi:ℝ)*d := by
    exact_mod_cast up_mul (u.hi*v.hi) hd
  refine ⟨Nat.mod_lt _ (by decide),?_,?_⟩
  · apply le_of_mul_le_mul_right _ hd'
    rw [← he]
    exact h₁.trans (mul_le_mul hu.2.1 hv.2.1 (by positivity) (target_pos _).le)
  apply le_of_mul_le_mul_right _ hd'
  rw [← he]
  exact (mul_le_mul hu.2.2 hv.2.2 (target_pos _).le (by positivity)).trans h₂

theorem entry_of_narrow (hu : Valid u) (h : narrow u = true) :
    Entry R8 u.r (digit u) := by
  have hp : 0 < (Bin:ℝ) := by unfold Bin; positivity
  have hs : target u.r = ((D:ℝ)*grid R8 u.r)*Bin := by
    have hc : S = D * Bin := by decide
    unfold target
    rw [hc,Nat.cast_mul]
    ring
  have hl : (digit u:ℝ)*Bin ≤ u.lo := by exact_mod_cast Nat.div_mul_le_self u.lo Bin
  have hh : (u.hi:ℝ) < ((digit u:ℝ)+1)*Bin := by
    exact_mod_cast (of_decide_eq_true h : u.hi < (digit u+1)*Bin)
  have h₁ := hl.trans hu.2.1
  have h₂ := hu.2.2.trans_lt hh
  rw [hs] at h₁ h₂
  unfold Entry
  symm
  apply Nat.floor_eq_iff (mul_nonneg (by positivity) (grid_pos _ _).le) |>.mpr
  exact ⟨le_of_mul_le_mul_right h₁ hp,lt_of_mul_lt_mul_right h₂ hp.le⟩

def first : Box := ⟨0,S,S⟩

theorem first_valid : Valid first := by
  simp [Valid,first,target,grid]

#print axioms target_product
#print axioms root_sound
#print axioms advance_valid
#print axioms entry_of_narrow
#print axioms first_valid

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def lowStep : Box := ⟨131331261814041071160423041270,173688133855974293135356477513032917242418962445538567879322084004296321503380,173688133855974293135356477513032917242418962445538567879322084004296321503478⟩
theorem lowStep_valid : Valid lowStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms lowStep_valid

def midStep : Box := ⟨23000667787681964201997676096,124313584354813008181587710121855927599603314186401242232057387158505960780478,124313584354813008181587710121855927599603314186401242232057387158505960780578⟩
theorem midStep_valid : Valid midStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms midStep_valid

def highStep : Box := ⟨220862202603956479362475405239,228989097047942726959076803905737854435227487475659885682794905855146997592536,228989097047942726959076803905737854435227487475659885682794905855146997592640⟩
theorem highStep_valid : Valid highStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms highStep_valid

def start0 : Box := ⟨16961053714095161957227665370,122017063313018527183968381419137072290557994707761410650610668788479074081882,122017063313018527183968381419137072290557994707761410650610668788479074081979⟩
theorem start0_valid : Valid start0 :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms start0_valid

def start1 : Box := ⟨17741337698524153040136130699,122311357609843901560177343909094583896286325152620626468085539653008699818450,122311357609843901560177343909094583896286325152620626468085539653008699818547⟩
theorem start1_valid : Valid start1 :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms start1_valid

def start2 : Box := ⟨18521621682953144123044596028,122606361718320141171202809869655662523678506246115344624515087651826571751810,122606361718320141171202809869655662523678506246115344624515087651826571751908⟩
theorem start2_valid : Valid start2 :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms start2_valid

def start3 : Box := ⟨19301905667382135205953061357,122902077350449772532159393814457355021167702189204503981678486662877995816571,122902077350449772532159393814457355021167702189204503981678486662877995816668⟩
theorem start3_valid : Valid start3 :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms start3_valid
end Winding.SlopeProducts.Mix


/-!
# Checked contiguous pages of interval products

A page proves the endpoint triple, as well as every intermediate floor.
An append requires the very same endpoint as its right-hand start.
-/
namespace Winding.SlopeProducts.Mix

def phase (u v : Box) (n : ℕ) : ℕ := (u.r+v.r*n)%R8

def read (u v : Box) : ℕ → ℕ
  | 0 => digit u
  | i+1 => read (advance u v) v i

def testPage (u v w : Box) : ℕ → Bool
  | 0 => u.r == w.r && u.lo == w.lo && u.hi == w.hi
  | i+1 => narrow u && testPage (advance u v) v w i

structure Segment (u v w : Box) (n : ℕ) where
  get : ℕ → ℕ
  ok : Valid u → Valid v → Valid w ∧ w.r = phase u v n ∧
    ∀ i < n, Entry R8 (phase u v i) (get i)

variable {u v w z : Box} {n m : ℕ}

private theorem phase_step (u v : Box) (i : ℕ) :
    phase (advance u v) v i = phase u v (i+1) := by
  dsimp only [phase,advance]
  rw [Nat.mod_add_mod]
  congr 1
  ring

theorem page_sound (h : testPage u v w n = true) (hu : Valid u) (hv : Valid v) :
    Valid w ∧ w.r = phase u v n ∧ ∀ i < n, Entry R8 (phase u v i) (read u v i) := by
  induction n generalizing u with
  | zero =>
    simp only [testPage,Bool.and_eq_true,beq_iff_eq] at h
    have hw : u = w := by
      cases u
      cases w
      simp only [Box.mk.injEq]
      exact ⟨h.1.1,h.1.2,h.2⟩
    subst w
    exact ⟨hu,by simp [phase,Nat.mod_eq_of_lt hu.1],fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rw [testPage,Bool.and_eq_true] at h
    obtain ⟨he,hr,hg⟩ := ih h.2 (advance_valid hu hv)
    refine ⟨he,hr.trans (phase_step u v n),?_⟩
    intro i hi
    cases i with
    | zero =>
      have hz : phase u v 0 = u.r := by simp [phase,Nat.mod_eq_of_lt hu.1]
      rw [hz,read]
      exact entry_of_narrow hu h.1
    | succ i =>
      rw [read,← phase_step]
      exact hg _ (by omega)

def page (u v w : Box) (n : ℕ) (h : testPage u v w n = true) : Segment u v w n :=
  ⟨read u v,page_sound h⟩

private theorem phase_add (he : w.r = phase u v n) (i : ℕ) :
    phase w v i = phase u v (n+i) := by
  unfold phase at he ⊢
  rw [he,Nat.mod_add_mod,mul_add,Nat.add_assoc]

def append (a : Segment u v w n) (b : Segment w v z m) : Segment u v z (n+m) where
  get i := if i < n then a.get i else b.get (i-n)
  ok hu hv := by
    obtain ⟨hw,he,ha⟩ := a.ok hu hv
    obtain ⟨hz,hf,hb⟩ := b.ok hw hv
    refine ⟨hz,hf.trans (phase_add he m),?_⟩
    intro i hi
    split
    · exact ha i (by assumption)
    have h := hb (i-n) (by omega)
    rw [phase_add he,Nat.add_sub_of_le (by omega)] at h
    exact h

theorem append_entry (a : Segment u v w n) (b : Segment w v z m)
    (hu : Valid u) (hv : Valid v) :
    ∀ i < n+m, Entry R8 (phase u v i) ((append a b).get i) :=
  ((append a b).ok hu hv).2.2

#print axioms page_sound
#print axioms append_entry
end Winding.SlopeProducts.Mix
