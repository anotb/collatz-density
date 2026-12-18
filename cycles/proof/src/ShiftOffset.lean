import FirstBarrier
import ShortContact

/-!
# Entering a tilted row from a finite path

We translate the row index instead of moving the starting date.
At an intermediate date the old lower bound absorbs the translation,
so the existing tilted scan still contains the row.
-/
namespace Winding.History.OpenPath.FirstTilt
open Shift First Real SlopeOrigin
noncomputable section

variable {x w i n y d : ℕ}

open Slope
variable {a N : ℕ}

def plane (K : ℤ) (a : ℕ) : ℤ := M*K + budget - a

/-- The offset exists with the right sign since P is a unit modulo Q. -/
theorem translate (K : ℤ) :
    ∃ a < Q, (plane K a - (budget + slope*a)) % denom = 0 := by
  let A := (52449289519716 : ℤ)*K
  let a := (A % (Q : ℤ)).toNat
  have hq : 0 < (Q : ℤ) := by decide
  have ha : (a : ℤ) = A % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hlt : a < Q := by
    have h : (a : ℤ) < (Q : ℤ) := ha.trans_lt (Int.emod_lt_of_pos _ hq)
    exact_mod_cast h
  refine ⟨a,hlt,Int.emod_eq_zero_of_dvd ?_⟩
  refine ⟨P*(A/Q) - 83130157078217*K,?_⟩
  unfold plane Slope.slope denom
  rw [ha,Int.emod_def]
  unfold A
  norm_num [P,Q]
  ring

theorem first_contact (scan : FiniteWindow.FastMixed)
    (h : Stretch x w n) (ha : a < Q) :
    Short.Contact w (plane (B w) a) 0 := by
  have hx := h.big
  have h₀ : x ≤ w := h.stays 0 (Nat.zero_le _)
  refine ⟨w,0,⟨h.unit,by decide,rfl⟩,?_⟩
  simp only [score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  apply Int.floor_lt.mpr
  have he := (origin scan h).trans (add_lt_add_right (small_charge hx) _)
  have hc := log_le_log (shifted_pos (c:=3/2) le_rfl (by omega : 2^48 ≤ w))
    (show (w:ℝ)-3/2 ≤ w by linarith)
  have hb : (a:ℝ) < Q := by exact_mod_cast ha
  have hp : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [div_lt_iff₀ hp]
  have hhb := mul_lt_mul_of_pos_right hb hp
  norm_num [plane,denom,M,budget,Q,ell] at he hhb ⊢
  linarith only [he,hc,hhb,hp]

theorem translated_net (scan : FiniteWindow.FastMixed) (h : Stretch x w n)
    (hi : i ≤ n) (hc : Short.Below w (plane (B w) a) i y d) :
    (a:ℤ) + oddCount w i - oddCount y d < budget := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have hd : B w ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount w i :=
    (level scan h hi).trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by decide : 0 ≤ M)
  have h₂ := hc.2
  unfold score at h₁ h₂
  unfold plane Slope.slope denom at h₂
  linarith only [h₁,h₂,floor_lift y]

/-- Find a contact with fewer than 4096 steps left. -/
theorem terminal_contact (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 550000005500016 ≤ N) (h : Stretch x w n) :
    ∃ a < Q, ∃ i ≤ n, n < i+4096 ∧ Short.Contact w (plane (B w) a) i := by
  obtain ⟨a,ha,hal⟩ := translate (B w)
  refine ⟨a,ha,?_⟩
  classical
  let U := (Finset.range (n+1)).filter (Short.Contact w (plane (B w) a))
  have hU : U.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), first_contact scan h ha⟩⟩
  let i := U.max' hU
  have hiU : i ∈ U := Finset.max'_mem U hU
  obtain ⟨hi',hc⟩ := Finset.mem_filter.mp hiU
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
  refine ⟨i,hi,?_,hc⟩
  by_contra! he
  have hf : ∀ j ≤ i+4096, 2^60 ≤ shortcut^[j] w := by
    intro j hj
    exact (le_trans (by decide : 2^60 ≤ (2:ℕ)^64) h.big).trans (h.stays j (hj.trans he))
  obtain ⟨j,hj,hj',hjc⟩ := Short.certified (by decide) rows hf hal hc
    (fun y d hb => by
      have := translated_net scan h hi hb
      unfold budget at this
      omega)
  have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hjc⟩
  exact hj.not_ge (Finset.le_max' U j hjU)

#print axioms translate
#print axioms first_contact
#print axioms translated_net
#print axioms terminal_contact
end
end Winding.History.OpenPath.FirstTilt
