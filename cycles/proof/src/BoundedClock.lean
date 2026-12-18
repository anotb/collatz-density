import BoundedContact

/-! Integer alignment with a past witness. No extremum of D on a ray is needed. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

abbrev q0 : ℕ := 483615324366283
abbrev p0 : ℤ := 766512153894657
abbrev Q1 : ℕ := 914781359212850
abbrev P1 : ℤ := 1449894150711097

variable {x i j c k N : ℕ} {K : ℤ} {F T : Table}

def shift (z i : ℕ) : ℤ := (Q : ℤ)*i - P*oddCount z i

theorem D_add (z i j : ℕ) :
    D z (i+j) = D (shortcut^[i] z) j + shift z i := by
  unfold D shift
  rw [oddCount_add,Nat.add_comm i j,Function.iterate_add_apply,Nat.cast_add,Nat.cast_add]
  ring

theorem b_add (z i j : ℕ) :
    b z (i+j) = b (shortcut^[i] z) j + (shift z i : ℝ) := by
  unfold b shift
  rw [oddCount_add,Nat.add_comm i j,Function.iterate_add_apply,Nat.cast_add,Nat.cast_add]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

private theorem allowance : 600119*eta < ell/100000000 := by
  norm_num [eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

private theorem upper_zero (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (hu : x%3 ≠ 0) (hn : Nonsettling x) (i : ℕ) :
    b x i < (B x : ℝ) + 100000001/100000000 := by
  have h := any_prefix hs hv hm hu hn i
  rw [cost_log (by omega : 0 < x),potential] at h
  apply lt_of_mul_lt_mul_left _ ell_pos.le
  rw [b,mul_sub,mul_add,mul_div_cancel₀ _ ell_pos.ne']
  have ht := h.trans (add_lt_add_of_le_of_lt le_rfl allowance)
  calc
    _ = log (shortcut^[i] x) - log x -
        ell*((P : ℝ)*oddCount x i - (Q : ℝ)*i) + log x := by ring
    _ < ell*((B x : ℝ)+1) - log x + ell/100000000 + log x :=
      add_lt_add_of_lt_of_le ht le_rfl
    _ = _ := by ring

theorem upper (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) (hij : i ≤ j) :
    b x j < (D x i:ℝ) + beta := by
  have hb := upper_zero h.floor h.front h.old (unit_forward hu i)
    (high_nonsettling (high_forward hf i)) (j-i)
  have ht := b_add x i (j-i)
  rw [Nat.add_sub_of_le hij] at ht
  rw [ht,D]
  unfold beta shift
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [hb]

theorem lower (hu : x%3 ≠ 0) (hf : High x) (i : ℕ) :
    (D x i:ℝ) ≤ b x i := by
  have hu' := unit_forward hu i
  have hle : (B (shortcut^[i] x):ℝ) ≤ hgt Q (shortcut^[i] x) := by
    exact_mod_cast empty_bound hu'
  have hh := (mul_le_mul_of_nonneg_left hle ell_pos.le).trans (height_bounds (hf i)).1
  have hs := log_le_log (shifted_pos (c := 3/2) le_rfl (hf i))
    (sub_le_self _ (show (0:ℝ) ≤ 3/2 by norm_num))
  have hl : (B (shortcut^[i] x):ℝ) ≤ log (shortcut^[i] x) / ell := by
    rw [le_div_iff₀ ell_pos,mul_comm]
    exact hh.trans hs
  unfold D b
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [hl]

theorem b_diff (hf : High x) (i j : ℕ) :
    ell * (b x (i+j) - b x i) = C (shortcut^[i] x) j := by
  have hp : 0 < shortcut^[i] x := lt_of_lt_of_le (by decide) (hf i)
  rw [b_add,cost_log hp]
  unfold b
  unfold shift
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  field_simp [ell_pos.ne']
  ring

def eps : ℝ := 1925 / 1000000000000000000

theorem eta_upper : eta < ell * eps := by
  norm_num [eps,eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

theorem loss_add (hf : High x) (i j : ℕ) :
    b x i - eps * oddCount (shortcut^[i] x) j ≤ b x (i+j) := by
  have ht := b_diff hf i j
  have hη := mul_le_mul_of_nonneg_right eta_upper.le
    (Nat.cast_nonneg (α := ℝ) (oddCount (shortcut^[i] x) j))
  have h₀ : 0 ≤ ∑ t ∈ range j, g (shortcut^[t] (shortcut^[i] x)) :=
    sum_nonneg (fun _ _ => g_nonneg _)
  unfold C at ht
  apply le_of_mul_le_mul_left _ ell_pos
  linarith only [ht,hη,h₀]

theorem loss (hf : High x) (hij : i ≤ j) :
    b x i - eps * ((oddCount x j:ℝ) - oddCount x i) ≤ b x j := by
  have ht := loss_add hf i (j-i)
  have he := oddCount_add x i (j-i)
  rw [Nat.add_sub_of_le hij] at ht he
  rw [he,Nat.cast_add,add_sub_cancel_left]
  exact ht

theorem odd_mono (x : ℕ) : Monotone (oddCount x) := by
  intro i j hij
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [oddCount_add]
  omega

theorem odd_at (hf : High x) (n : ℕ) : ∃ i, oddCount x i = n := by
  induction n with
  | zero => exact ⟨0,oddCount_zero x⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨a,ho,_,he⟩ := first_odd (lt_of_lt_of_le (by decide) (hf i) : 0 < shortcut^[i] x)
    refine ⟨i+(a+1),?_⟩
    rw [oddCount_add,hi,oddCount_succ,he,ho,zero_add]

/-- Alignment includes a past witness at or below K. -/
def Ready (x : ℕ) (K : ℤ) (c : ℕ) : Prop :=
  (∀ t : ℕ, (Q:ℤ) ∣ K - ((Q:ℤ)*t - P*c)) ∧
    ∃ i, oddCount x i ≤ c ∧ D x i ≤ K

private theorem align (hk : Q ≤ k) (M : ℤ) :
    ∃ r < k, ∀ t : ℕ, (Q : ℤ) ∣ M - ((Q : ℤ)*t - P*r) := by
  let A := -(52449289519716 : ℤ)*M
  let r := (A % (Q : ℤ)).toNat
  have hq : 0 < (Q : ℤ) := by decide
  have hr : (r : ℤ) = A % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hlt : r < Q := by
    have h : (r : ℤ) < (Q : ℤ) := hr.trans_lt (Int.emod_lt_of_pos _ hq)
    exact_mod_cast h
  refine ⟨r,hlt.trans_le hk,fun t => ⟨-83130157078217*M - P*(A/Q) - t,?_⟩⟩
  rw [hr,Int.emod_def]
  unfold A
  norm_num [P,Q]
  ring

theorem ready_start (x : ℕ) : ∃ c < Q, Ready x (D x 0) c := by
  obtain ⟨r,hr,h⟩ := align (le_refl Q) (D x 0)
  exact ⟨r,hr,h,0,by simp,le_rfl⟩

theorem ready_next (hr : Ready x K c) {p : ℤ} {q : ℕ}
    (he : P*q - (Q:ℤ)*p = 1) (hd : ∃ j, oddCount x j ≤ c+q ∧ D x j < K) :
    Ready x (K-1) (c+q) := by
  obtain ⟨j,hj,hj'⟩ := hd
  refine ⟨?_,j,hj,by omega⟩
  intro t
  obtain ⟨v,hv⟩ := hr.1 t
  refine ⟨v+p,?_⟩
  rw [Nat.cast_add]
  linarith only [he,hv]

theorem rebase (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) (hr : Ready x K c) :
    ∃ i, oddCount x i = c ∧ (Q:ℤ) ∣ K - shift x i ∧
      b (shortcut^[i] x) 0 < ((K - shift x i:ℤ):ℝ) + beta := by
  obtain ⟨j,hj,hd⟩ := hr.2
  obtain ⟨m,hm⟩ := odd_at (high_forward hf j) (c - oddCount x j)
  let i := j+m
  have he : oddCount x i = c := by unfold i; rw [oddCount_add,hm]; omega
  refine ⟨i,he,by unfold shift; rw [he]; exact hr.1 i,?_⟩
  have ht := upper h hu hf (Nat.le_add_right j m)
  have hb := b_add x i 0
  rw [Nat.add_zero] at hb
  have hr' : (D x j:ℝ) ≤ K := by exact_mod_cast hd
  change b x i < _ at ht
  rw [Int.cast_sub]
  linarith only [ht,hb,hr']

#print axioms upper
#print axioms lower
#print axioms loss
#print axioms odd_at
#print axioms rebase
end
end Winding.Slope.Bounded
