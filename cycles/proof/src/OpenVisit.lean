import OpenPrefix
import VisitCount

/-!
# Occupation of the odd inputs at or below 2^73

The counter uses the date of the odd input, with multiplicity.
The statements apply to consecutive windows starting strictly after
the first odd input. The window may be empty.
-/
namespace Winding.History.OpenPath
open Shift Finset Real
noncomputable section

private def total (z i : ℕ) : ℝ := ∑ j ∈ range i, g (shortcut^[j] z)

private theorem total_add (z i j : ℕ) :
    total z (i+j) = total z i + total (shortcut^[i] z) j := by
  unfold total
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [Nat.add_comm i t,Function.iterate_add_apply]

private theorem even_run (x d : ℕ) :
    shortcut^[d] (2^d*x) = x ∧ oddCount (2^d*x) d = 0 ∧ total (2^d*x) d = 0 := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    let y := 2^d*x
    have he : 2*y % 2 = 0 := by omega
    have hs : shortcut (2*y) = y := by rw [shortcut,ite_eq_left he]; omega
    have hp : total (2*y) 1 = 0 := by simp [total,g,he]
    have hmul : 2^(d+1)*x = 2*y := by rw [pow_succ',mul_assoc]
    rw [hmul,Nat.add_comm d 1,oddCount_add,total_add,Nat.add_comm 1 d,Function.iterate_add_apply,
      Function.iterate_one,hs,oddCount_one,he,hp,zero_add,zero_add]
    exact ih

private theorem one_odd {x y d : ℕ} (hx : x%2 = 1) (hy : y%2 = 1)
    (ha : 2^d*y = 3*x+1) :
    shortcut^[d] x = y ∧ oddCount x d = 1 ∧ total x d = Visit.price x := by
  cases d with
  | zero => rw [pow_zero,one_mul] at ha; omega
  | succ d =>
    have hs : shortcut x = 2^d*y := by
      have h := shortcut_eq x
      rw [hx,pow_one] at h
      rw [pow_succ',mul_assoc] at ha
      omega
    obtain ⟨h₁,h₂,h₃⟩ := even_run y d
    have hp : total x 1 = Visit.price x := by simp [total,g,hx,Visit.price]
    rw [Nat.add_comm d 1,oddCount_add,total_add,Nat.add_comm 1 d,Function.iterate_add_apply,
      Function.iterate_one,hs,oddCount_one,hx,hp,h₁,h₂,h₃]
    simp

variable {x a : ℕ → ℕ}

theorem odd_traversal (ho : ∀ i, x i%2 = 1)
    (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1) (k : ℕ) :
    shortcut^[clock k a] (x 0) = x k ∧ oddCount (x 0) (clock k a) = k ∧
      (∑ j ∈ range (clock k a), g (shortcut^[j] (x 0))) =
        ∑ i ∈ range k, Visit.price (x i) := by
  change _ ∧ _ ∧ total (x 0) (clock k a) = _
  induction k with
  | zero => simp [total,clock]
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    obtain ⟨ht,hc,hp⟩ := one_odd (ho k) (ho (k+1)) (ha k)
    have he : clock (k+1) a = clock k a + a k := sum_range_succ a k
    rw [he,oddCount_add,total_add,Nat.add_comm (clock k a) (a k),
      Function.iterate_add_apply,h₁,h₂,h₃,ht,hc,hp,sum_range_succ]
    exact ⟨rfl,rfl,rfl⟩

private theorem odd_unit (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1) (s : ℕ) (hs : 0 < s) :
    x s % 3 ≠ 0 := by
  cases s with
  | zero => omega
  | succ s =>
    intro h
    have hh := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) (2^a s)
    rw [ha s] at hh
    omega

private theorem window_prices (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ho : ∀ i, x i%2 = 1) (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (hx : x 0%3 ≠ 0) (hn : Nonsettling (x 0)) (k : ℕ) :
    (∑ i ∈ range k, Visit.price (x i)) < ell + ((k:ℝ)+600120)*eta ∧
    (∑ i ∈ range k, Visit.price (x i)) < ell + ((k:ℝ)+600119)*eta := by
  obtain ⟨_,ht,hp⟩ := odd_traversal ho ha k
  have h₁ := certified_sum_uniform hs hm hx hn (clock k a)
  have h₂ := certified_sum hs hm hx hn (clock k a)
  rw [ht,hp] at h₁ h₂
  have hf : 2^48 ≤ x 0 := stays_high hs hx hn 0
  exact ⟨h₁,by linarith only [h₂,log_saving hf]⟩

private theorem slope :
    15994355 * (10000 * (Visit.M:ℝ) * eta) < 14019 := by
  norm_num [Visit.M,Visit.H,eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

private theorem intercept :
    15994355 * (10000 * (Visit.M:ℝ) * (ell + 600120*eta) + 6614) <
      14019 * (519686648684053:ℝ) := by
  norm_num [Visit.M,Visit.H,eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

private theorem intercept_sharp :
    15994355 * (10000 * (Visit.M:ℝ) * (ell + 600119*eta) + 6614) <
      14019 * (519686648684052:ℝ) := by
  norm_num [Visit.M,Visit.H,eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

private theorem assemble {k v m : ℕ} {t fees : ℝ}
    (hl : 14019*(v:ℝ) ≤ 10000 * (Visit.M:ℝ) * fees + 6614)
    (hu : fees < ell + ((k:ℝ)+t)*eta)
    (hi : 15994355 * (10000 * (Visit.M:ℝ) * (ell + t*eta) + 6614) <
      14019 * (m:ℝ)) :
    15994355*v < k+m := by
  have ht : 15994355*(v:ℝ) < k+(m:ℝ) := by
    linarith only [hl, mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ)<10000*Visit.M),
      mul_le_mul_of_nonneg_left slope.le (Nat.cast_nonneg (α:=ℝ) k), hi]
  exact_mod_cast ht

theorem odd_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (ho : ∀ i, x i%2 = 1) (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (hn : ¬ ∃ t, ordinary^[t] (x 0) = 1) (s k : ℕ) (hstart : 0 < s) :
    15994355 * Visit.visits (fun i => x (s+i)) k < k + 519686648684053 ∧
    15994355 * Visit.visits (fun i => x (s+i)) k < k + 519686648684052 := by
  let y := fun i => x (s+i)
  let b := fun i => a (s+i)
  have hy : ∀ i, y i%2 = 1 := fun i => ho (s+i)
  have hb : ∀ i, 2^b i * y (i+1) = 3*y i+1 := fun i => ha (s+i)
  have hunit : y 0 % 3 ≠ 0 := odd_unit ha s hstart
  have hns : Nonsettling (y 0) := by
    change Nonsettling (x s)
    rw [← (odd_traversal ho ha s).1]
    exact nonsettling_forward hn _
  have hf (i : ℕ) : 2^48 ≤ y i := by
    rw [← (odd_traversal hy hb i).1]
    exact stays_high hs hunit hns _
  have span : Visit.Span k y b :=
    ⟨fun i _ => (by decide : 0 < 2^48).trans_le (hf i),fun i _ => hb i⟩
  have hc := Visit.occupation span (fun i _ => hf i) (fun i _ => hy i)
  obtain ⟨h₁,h₂⟩ := window_prices hs hm hy hb hunit hns k
  exact ⟨assemble hc h₁ intercept,assemble hc h₂ intercept_sharp⟩

theorem escape97 (ho : ∀ i, x i%2 = 1) (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (hn : ¬ ∃ t, ordinary^[t] (x 0) = 1)
    (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (s k : ℕ) (hstart : 0 < s) :
    15994355 * Visit.visits (fun i => x (s+i)) k < k + 519686648684053 :=
  (odd_window hs hm ho ha hn s k hstart).1

theorem escape97_sharp (ho : ∀ i, x i%2 = 1) (ha : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (hn : ¬ ∃ t, ordinary^[t] (x 0) = 1)
    (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (s k : ℕ) (hstart : 0 < s) :
    15994355 * Visit.visits (fun i => x (s+i)) k < k + 519686648684052 :=
  (odd_window hs hm ho ha hn s k hstart).2

#print axioms odd_traversal
#print axioms odd_window
#print axioms escape97
#print axioms escape97_sharp
end
end Winding.History.OpenPath
