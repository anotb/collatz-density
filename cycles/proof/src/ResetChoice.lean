import ResetSteps

/-! The three possible signed offsets and exact placement of the first line. -/
namespace Winding.History.OpenPath.Reset
open Slope
noncomputable section

def origin (K : ℤ) : ℤ := (52449289519716*K) % (Q:ℤ)

def Allowed (K l : ℤ) : Prop :=
  l = 0 ∨ l = max 0 (budget - Q - origin K) ∨ l = budget - origin K

structure Choice (K : ℤ) (s : ℝ) (a : ℤ) : Prop where
  aligned : Aligned K a
  low : allowance < (Q:ℤ) + a
  high : a ≤ budget
  paid : (budget:ℝ) - Q - a ≤ s
  entry : 0 ≤ a → s < (budget:ℝ) - a ∨ a ≤ allowance
  allowed : Allowed K (max 0 (budget - Q - a))

variable {K a : ℤ} {s : ℝ} {n k v : ℕ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop}

theorem origin_aligned (K : ℤ) : Aligned K (origin K) := by
  refine ⟨P*(52449289519716*K/Q) - 83130157078217*K,?_⟩
  rw [origin,Int.emod_def]
  norm_num [P,Q]
  ring

/-- A positive translate is tried first. A negative start is used only
when the interval of admissible entry prices misses the first two. -/
theorem choose_offset (K : ℤ) (hs : 0 ≤ s) : ∃ a, Choice K s a := by
  let c := origin K
  have hp : 0 < (Q:ℤ) := by decide
  have hc : 0 ≤ c := Int.emod_nonneg _ hp.ne'
  have hc' : c < Q := Int.emod_lt_of_pos _ hp
  have ha : Aligned K c := origin_aligned _
  have hq : (Q:ℤ) < budget := by decide
  have hq' : budget ≤ 2*(Q:ℤ) := by decide
  have hε : allowance < Q := by decide
  by_cases h : s < (budget:ℝ) - Q - c
  · have hb : (c:ℝ) + Q < budget := by linarith only [hs,h]
    have hb' : c + (Q:ℤ) < budget := by exact_mod_cast hb
    refine ⟨c+Q,?_,by omega,hb'.le,?_,?_,?_⟩
    · obtain ⟨d,hd⟩ := ha
      exact ⟨d-P,by linarith only [hd]⟩
    · have hz : (budget:ℝ) - Q - (c+Q:ℤ) ≤ 0 := by
        have hi : budget - (Q:ℤ) - (c+Q) ≤ 0 := by omega
        exact_mod_cast hi
      exact hz.trans hs
    · intro _
      left
      rw [Int.cast_add,Int.cast_natCast]
      linarith only [h]
    exact Or.inl (max_eq_left (by omega))
  by_cases he : s < (budget:ℝ) - c ∨ c ≤ allowance
  · exact ⟨c,ha,by omega,by omega,not_lt.mp h,fun _ => he,Or.inr (Or.inl rfl)⟩
  have hn := not_or.mp he
  have hne := not_lt.mp hn.1
  have hlarge := not_le.mp hn.2
  refine ⟨c-Q,?_,by omega,by omega,?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := ha
    exact ⟨d+P,by linarith only [hd]⟩
  · rw [Int.cast_sub,Int.cast_natCast]
    linarith only [hne]
  · intro h'
    omega
  right
  right
  change max 0 (budget - (Q:ℤ) - (c-Q)) = budget-c
  omega

theorem Choice.lower (ha : Choice K s a) (hs : 0 ≤ s) :
    ((max 0 (budget - Q - a):ℤ):ℝ) ≤ s := by
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_sub,Int.cast_natCast]
  exact max_le hs ha.paid

theorem Rules.first (h : Rules n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (ha : Choice K s a) (hroom : 4216 ≤ a + J n) :
    Started n J C K a := by
  rcases lt_or_ge a 0 with hn|hp
  · exact h.wait_for ha.aligned hroom (Nat.zero_le n) hz.le (by rw [h.zero]; omega)
  have hl : 0 ≤ a + J 0 := by rw [h.zero]; omega
  refine ⟨ha.aligned,0,Nat.zero_le _,hl,by rw [h.zero,Nat.cast_zero,add_zero]; exact ha.high,?_⟩
  rcases ha.entry hp with ht|ht
  · exact he a ht
  exact h.enter K a 0 (Nat.zero_le _) hz.le hl (by rw [h.zero]; omega)

/-- Every case with at least one residual Q has room for the stage v reset. -/
theorem Rules.stage (h : Rules n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0) (ha : Choice K s a)
    (hk : J n + 1 = k) (hv : v*914781359212850 + Q ≤ k) :
    Started n J C (K-v) (a-period*v) := by
  have ht := ha.low
  have hroom : 4216 ≤ a - period*v + J n := by
    norm_num [period,allowance,Q] at ht hv ⊢
    omega
  have hf : 4216 ≤ a + J n := by
    unfold period at hroom
    omega
  exact h.iterate (h.first hz he ha hf) v hroom

#print axioms origin_aligned
#print axioms choose_offset
#print axioms Choice.lower
#print axioms Rules.first
#print axioms Rules.stage
end
end Winding.History.OpenPath.Reset
