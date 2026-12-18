import SlopeGrid

/-!
# Directed integer intervals for the three moving-grid columns

The four nontrivial seed bounds are certified by squaring the candidate
endpoints. The exact phase doubles modulo R. At the last phase the
universal bounds 1 and 2 suffice. No decimal logarithm is used.
-/
namespace Winding.SlopeProducts.Cert
open Shift

abbrev S : ℕ := 2^256
abbrev Bin : ℕ := 2^129

structure Box where
  r : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def target (r : ℕ) : ℝ := (S:ℝ)*grid R r

def Valid (u : Box) : Prop :=
  u.r < R ∧ (u.lo:ℝ) ≤ target u.r ∧ target u.r ≤ u.hi

def scale (r s : ℕ) : ℕ := if r+s < R then S else 2*S
def up (a b : ℕ) : ℕ := (a+b-1)/b

def square (u : Box) : Box :=
  let d := scale u.r u.r
  ⟨(u.r+u.r)%R,up (u.lo*u.lo) d,u.hi*u.hi/d⟩

def broad (u : Box) : Bool := decide (u.lo ≤ S) && decide (2*S ≤ u.hi)

def rootTest (u : Box) : ℕ → Bool
  | 0 => broad u
  | k+1 => rootTest (square u) k

def advance (u v : Box) : Box :=
  let d := scale u.r v.r
  ⟨(u.r+v.r)%R,u.lo*v.lo/d,up (u.hi*v.hi) d⟩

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

private theorem coarse (hr : r < R) : (S:ℝ) ≤ target r ∧ target r ≤ 2*(S:ℝ) := by
  have hq : 0 < (R:ℤ) := by decide
  have hs : 0 < (S:ℝ) := by unfold S; positivity
  have hl := grid_mono hq (show (0:ℤ) ≤ r by positivity)
  have hh := grid_mono hq (show (r:ℤ) ≤ R by exact_mod_cast hr.le)
  rw [grid_q hq] at hh
  rw [show grid R 0 = 1 by simp [grid]] at hl
  unfold target
  exact ⟨le_mul_of_one_le_right hs.le hl,
    (mul_le_mul_of_nonneg_left hh hs.le).trans_eq (mul_comm _ _)⟩

/-- The factor of two is exactly the carry of the integer residues. -/
theorem target_product (hr : r < R) (hs : s < R) :
    target r * target s = target ((r+s)%R) * scale r s := by
  have h : grid R (r+s : ℕ) = grid R r * grid R s := by
    rw [Int.natCast_add,grid_mul]
  unfold target scale
  by_cases he : r+s < R
  · rw [ite_eq_left he,Nat.mod_eq_of_lt he,h]
    ring
  have hmod : (r+s)%R + R = r+s := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by unfold R at *; omega)]
    omega
  have h' : grid R (r+s : ℕ) = grid R ((r+s)%R : ℕ) * 2 := by
    conv_lhs => rw [← hmod]
    rw [Int.natCast_add,grid_mul,grid_q (by decide : 0 < (R:ℤ))]
  rw [ite_eq_right he,← mul_mul_mul_comm,← h,h',Nat.cast_mul]
  push_cast
  ring

private theorem unsquare (hr : u.r < R) (h : Valid (square u)) : Valid u := by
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

theorem root_sound (hr : u.r < R) (h : rootTest u n = true) : Valid u := by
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
    Entry R u.r (digit u) := by
  have hp : 0 < (Bin:ℝ) := by unfold Bin; positivity
  have hs : target u.r = ((D:ℝ)*grid R u.r)*Bin := by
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

/-- The initial position and the three strides are the only nontrivial seeds. -/
def start : Box :=
  ⟨B₀,
   180517247037304624802898571770059735781289212224602084841068169439082201043730,
   180517247037304624802898571770059735781289212224602084841068169439082201043800⟩

def lowStep : Box :=
  ⟨A%R,
   173688133855974293135356477513061474649399076612220481230179453683860071405095,
   173688133855974293135356477513061474649399076612220481230179453683860071405160⟩

def midStep : Box :=
  ⟨A*W%R,
   124313584354813008181587711461369570233385009302204077728032221694335351958424,
   124313584354813008181587711461369570233385009302204077728032221694335351958489⟩

def highStep : Box :=
  ⟨A*(W*W)%R,
   228989097047942726959238508845764678639688108185470637271887831244541977523528,
   228989097047942726959238508845764678639688108185470637271887831244541977523598⟩

def first : Box := ⟨0,S,S⟩

theorem first_valid : Valid first := by
  simp [Valid,first,target,grid]

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem start_valid : Valid start :=
  root_sound (n := 252) (by decide) (by decide +kernel)

theorem low_valid : Valid lowStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

theorem mid_valid : Valid midStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

theorem high_valid : Valid highStep :=
  root_sound (n := 252) (by decide) (by decide +kernel)

#print axioms target_product
#print axioms root_sound
#print axioms advance_valid
#print axioms entry_of_narrow
#print axioms first_valid
#print axioms start_valid
#print axioms low_valid
#print axioms mid_valid
#print axioms high_valid
end Winding.SlopeProducts.Cert
