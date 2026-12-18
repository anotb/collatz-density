import ResetChoice

/-! Endpoint arithmetic at stages v and v+1. -/
namespace Winding.History.OpenPath.Reset
open Slope
noncomputable section

def OldEnd (n : ℕ) (D : ℕ → ℤ) (K : ℤ) (v : ℕ) (Z R : ℝ) : Prop :=
  ∀ i ≤ n, Z < (M:ℝ)*((D i:ℝ) - K + 1 + v) + R

def FineEnd (n : ℕ) (C : ℤ → ℤ → ℕ → Prop) (K : ℤ) (k v : ℕ) (Z R : ℝ) : Prop :=
  ∀ L a : ℤ, ∀ i ≤ n, n < i+4096 → C L a i →
    Z < (M:ℝ)*((L:ℝ) - K + v) + budget - a - k + R

/-- Retain the actual witness for any later integer endpoint estimate. -/
def Witness (n : ℕ) (D : ℕ → ℤ) (C : ℤ → ℤ → ℕ → Prop) (K : ℤ) (v : ℕ)
    (a l : ℤ) : Prop :=
  (l = 0 ∧ ∃ i ≤ n, D i < K-v) ∨
  (l = max 0 (budget - Q - a) ∧
    ∃ i ≤ n, n < i+4096 ∧ C (K-v) (a-period*v) i)

variable {K a : ℤ} {s Z R : ℝ} {n k v : ℕ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop}

theorem Rules.endpoint (h : Rules n J D C)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (hr : Started n J C (K-v) (a-period*v)) :
    (Z < R ∧ ∃ i ≤ n, D i < K-v) ∨
    (Z < (budget:ℝ) - a + period*v - k + R ∧
      ∃ i ≤ n, n < i+4096 ∧ C (K-v) (a-period*v) i) := by
  obtain ⟨i,hi,_,_,hc,hd|ht⟩ := h.stop hr
  · have hl : (D i:ℝ) ≤ (K:ℝ) - v - 1 := by
      exact_mod_cast (show D i ≤ K-v-1 by omega)
    have he := hold i hi
    norm_num [M] at he
    exact Or.inl ⟨by linarith only [hl,he],i,hi,hd⟩
  have he := hfine _ _ i hi ht hc
  push_cast at he
  refine Or.inr ⟨?_,i,hi,ht,hc⟩
  norm_num [budget,period]
  linarith only [he]

/-- At least two residual Q force another reset. No lower bound on all
earlier prices is assumed, since each stage stops at its own first drop. -/
theorem Rules.limit (h : Rules n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (hk : J n + 1 = k) (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R) :
    k < v*914781359212850 + 2*Q := by
  by_contra! hb
  obtain ⟨a,ha⟩ := choose_offset K hs
  have hv : v*914781359212850 + Q ≤ k :=
    (Nat.add_le_add_left (show Q ≤ 2*Q by decide) _).trans hb
  have hr := h.stage hz he ha hk hv
  have hpair : (v:ℝ)*914781359212850 + 862332069693134 ≤ k := by
    exact_mod_cast hb
  have hp := ha.paid
  norm_num [budget,Q] at hp
  have hsmall : Z < R := by
    rcases h.endpoint hold hfine hr with ⟨hl,_⟩|⟨hl,_⟩
    · exact hl
    norm_num [budget,period] at hl
    linarith only [hl,hpair,hZ,hp,hR]
  have hlarge : 62183970653433 < (a:ℝ) := by
    linarith only [hp,hsmall,hZ,hR]
  have hlarge' : 62183970653433 < a := by exact_mod_cast hlarge
  have hroom : 4216 ≤ a-period*v-period + J n := by
    norm_num [period,Q] at hb ⊢
    omega
  obtain ⟨i,hi,_,_,hc,hd|ht⟩ := h.stop (h.advance hr hroom)
  · have hl : (D i:ℝ) ≤ (K:ℝ) - v - 2 := by
      exact_mod_cast (show D i ≤ K-v-2 by omega)
    have ho := hold i hi
    norm_num [M] at ho
    linarith only [hs,hZ,hl,ho,hR]
  have ht' := hfine _ _ i hi ht hc
  norm_num [budget,M,period] at ht'
  linarith only [ht',hpair,hZ,hp,hR]

theorem Rules.placement (h : Rules n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (hk : J n + 1 = k) (hs : 0 ≤ s)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (hp : k = v*914781359212850 + Q) :
    ∃ a l : ℤ, Choice K s a ∧ Allowed K l ∧ (l:ℝ) ≤ s ∧ Z < (l:ℝ)+R ∧
      Witness n D C K v a l := by
  obtain ⟨a,ha⟩ := choose_offset K hs
  have hr := h.stage hz he ha hk hp.ge
  rcases h.endpoint hold hfine hr with ⟨hl,hw⟩|⟨hl,hw⟩
  · exact ⟨a,0,ha,Or.inl rfl,by simpa using hs,by simpa using hl,Or.inl ⟨rfl,hw⟩⟩
  refine ⟨a,_,ha,ha.allowed,ha.lower hs,?_,Or.inr ⟨rfl,hw⟩⟩
  have hp' : (k:ℝ) = (v:ℝ)*period + Q := by
    rw [hp,Nat.cast_add,Nat.cast_mul]
    norm_num [period]
  have hmax : (budget:ℝ) - Q - a ≤ ((max 0 (budget - Q - a):ℤ):ℝ) := by
    exact_mod_cast (le_max_right (0:ℤ) (budget - Q - a))
  linarith only [hmax,hl,hp']

theorem Rules.resolve (h : Rules n J D C) (hz : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (hk : J n + 1 = k) (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R) :
    k < v*914781359212850 + 2*Q ∧
    (k = v*914781359212850 + Q →
      ∃ l : ℤ, Allowed K l ∧ (l:ℝ) ≤ s ∧ Z < (l:ℝ)+R) := by
  refine ⟨h.limit hz he hk hs hZ hR hold hfine,?_⟩
  intro hp
  obtain ⟨_,l,_,hl,hs',hZ',_⟩ := h.placement hz he hk hs hold hfine hp
  exact ⟨l,hl,hs',hZ'⟩

#print axioms Rules.endpoint
#print axioms Rules.limit
#print axioms Rules.placement
#print axioms Rules.resolve
end
end Winding.History.OpenPath.Reset
