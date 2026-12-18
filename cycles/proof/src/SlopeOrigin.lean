import OpenPrefix

/-!
# An aligned minimum on a cycle of exact slope

Use every shortcut date for the minimum, including the even dates.
At exact slope both coordinates are periodic. The prefix estimate from
a minimizing date therefore controls the whole orbit. Rotating the
starting departure translates both coordinates by an integer, and its
residue can be chosen freely modulo Q.
-/
namespace Winding.SlopeOrigin
open Shift History History.OpenPath Real Finset
noncomputable section

def D (z i : ℕ) : ℤ :=
  B (shortcut^[i] z) + (Q : ℤ)*i - P*oddCount z i

def b (z i : ℕ) : ℝ :=
  log (shortcut^[i] z) / ell + (Q : ℝ)*i - (P : ℝ)*oddCount z i

structure Origin (z : ℕ) (K : ℤ) : Prop where
  unit : z%3 ≠ 0
  missing : Nonsettling z
  high : High z
  aligned : (Q : ℤ) ∣ K
  attained : ∃ i : ℕ, D z i = K
  lower : ∀ i, K ≤ D z i
  upper : ∀ i, b z i < (K : ℝ) + 100000001/100000000
  incoming : ∀ i y s : ℕ, y%3 ≠ 0 → s ≤ 16 → shortcut^[s] y = shortcut^[i] z →
    (K : ℝ) ≤ log ((y : ℝ)-3/2)/ell + (P : ℝ)*oddCount y s - (Q : ℝ)*s +
      (Q : ℝ)*i - (P : ℝ)*oddCount z i

variable {k z n : ℕ} {x a : ℕ → ℕ} {F : Table}

/-- A shortcut trajectory above the floor cannot visit 1 on the ordinary clock. -/
theorem high_nonsettling (hh : High z) : Nonsettling z := by
  rintro ⟨t,ht⟩
  induction t using Nat.strong_induction_on generalizing z with
  | h t ih =>
    have hf : 2^48 ≤ z := hh 0
    have hf' : High (shortcut z) := high_forward hh 1
    cases t with
    | zero => change z = 1 at ht; omega
    | succ t =>
      rw [Function.iterate_succ_apply] at ht
      by_cases he : z%2 = 0
      · have ha : ordinary z = shortcut z := by
          rw [ordinary,shortcut,ite_eq_left he,ite_eq_left he]
        rw [ha] at ht
        exact ih t (by omega) hf' ht
      cases t with
      | zero => change ordinary z = 1 at ht; rw [ordinary,ite_eq_right he] at ht; omega
      | succ t =>
        have ha : ordinary (ordinary z) = shortcut z := by
          have hp : (3*z+1)%2 = 0 := by omega
          simp only [ordinary,shortcut,ite_eq_right he,ite_eq_left hp]
        rw [Function.iterate_succ_apply,ha] at ht
        exact ih t (by omega) hf' ht

private def shift (z i : ℕ) : ℤ := (Q : ℤ)*i - P*oddCount z i

private theorem D_add (z i j : ℕ) :
    D z (i+j) = D (shortcut^[i] z) j + shift z i := by
  unfold D shift
  rw [oddCount_add,Nat.add_comm i j,Function.iterate_add_apply,Nat.cast_add,Nat.cast_add]
  ring

private theorem b_add (z i j : ℕ) :
    b z (i+j) = b (shortcut^[i] z) j + (shift z i : ℝ) := by
  unfold b shift
  rw [oddCount_add,Nat.add_comm i j,Function.iterate_add_apply,Nat.cast_add,Nat.cast_add]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

private theorem periodic_min (hn : 0 < n) (u : ℕ → ℤ) (h : ∀ i, u (n+i) = u i) :
    ∃ d < n, ∀ i, u d ≤ u i := by
  obtain ⟨d,hd,hm⟩ := exists_min_image (range n) u (nonempty_range_iff.mpr hn.ne')
  refine ⟨d,mem_range.mp hd,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < n
    · exact hm i (mem_range.mpr hi)
    have he := h (i-n)
    rw [Nat.add_sub_of_le (by omega)] at he
    rw [he]
    exact ih (i-n) (by omega)

private theorem allowance : 600119*eta < ell/100000000 := by
  norm_num [eta,ell,P,Q]
  linarith only [log_intervals.2.1,log_intervals.2.2.1]

private theorem upper_zero (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (hu : z%3 ≠ 0) (hn : Nonsettling z) (i : ℕ) :
    b z i < (B z : ℝ) + 100000001/100000000 := by
  have h := any_prefix hs hv hm hu hn i
  rw [cost_log (by omega : 0 < z),potential] at h
  apply lt_of_mul_lt_mul_left _ ell_pos.le
  rw [b,mul_sub,mul_add,mul_div_cancel₀ _ ell_pos.ne']
  have ht := h.trans (add_lt_add_of_le_of_lt le_rfl allowance)
  calc
    _ = log (shortcut^[i] z) - log z -
        ell*((P : ℝ)*oddCount z i - (Q : ℝ)*i) + log z := by ring
    _ < ell*((B z : ℝ)+1) - log z + ell/100000000 + log z :=
      add_lt_add_of_lt_of_le ht le_rfl
    _ = _ := by ring

private theorem upper_cycle (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (hu : z%3 ≠ 0) (hn : Nonsettling z)
    (hc : shortcut^[n] z = z) (he : shift z n = 0)
    {d : ℕ} (hd : d < n) (i : ℕ) :
    b z i < (D z d : ℝ) + 100000001/100000000 := by
  have hb := upper_zero hs hv hm (unit_forward hu d) (nonsettling_forward hn d) (n+i-d)
  have ht := b_add z d (n+i-d)
  rw [Nat.add_sub_of_le (by omega),b_add z n i,hc,he,Int.cast_zero,add_zero] at ht
  rw [ht,D]
  unfold shift
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [hb]

/-- A bound on the incoming floor also bounds each incoming logarithm. -/
theorem incoming_bound (hs : SmallDescent 48) (hh : High z) {K : ℤ}
    {i y s : ℕ} (hl : K ≤ D z i) (hy : y%3 ≠ 0) (hd : s ≤ 16)
    (he : shortcut^[s] y = shortcut^[i] z) :
    (K : ℝ) ≤ log ((y : ℝ)-3/2)/ell + (P : ℝ)*oddCount y s - (Q : ℝ)*s +
      (Q : ℝ)*i - (P : ℝ)*oddCount z i := by
  have hp : Path 16 (shortcut^[i] z) y s := ⟨hy,hd,he⟩
  have hf : 2^48 ≤ y := high_before hs hy he (high_forward hh i) 0
  have ha : (hgt Q y : ℝ) ≤ log ((y : ℝ)-3/2)/ell := by
    rw [le_div_iff₀ ell_pos,mul_comm]
    exact (height_bounds hf).1
  have hb : B (shortcut^[i] z) ≤ hgt Q y + P*oddCount y s - (Q : ℤ)*s :=
    best_le (hgt Q) P Q hp
  have ht : K ≤ hgt Q y + P*oddCount y s - (Q : ℤ)*s + (Q : ℤ)*i - P*oddCount z i :=
    hl.trans (sub_le_sub (add_le_add hb le_rfl) le_rfl)
  have hr : (K : ℝ) ≤ (hgt Q y : ℝ) + (P : ℝ)*oddCount y s - (Q : ℝ)*s +
      (Q : ℝ)*i - (P : ℝ)*oddCount z i := by exact_mod_cast ht
  exact hr.trans (sub_le_sub (add_le_add (sub_le_sub (add_le_add ha le_rfl) le_rfl) le_rfl) le_rfl)

/-- The preceding Farey denominator is the inverse of P modulo Q. -/
theorem denominator_dvd (he : (n : ℤ)*Q = (k : ℤ)*P) : Q ∣ k := by
  have ht : (k : ℤ) = (Q : ℤ) * ((n : ℤ)*52449289519716 - (k : ℤ)*83130157078217) := by
    norm_num [P,Q] at he ⊢
    linarith only [he]
  have hd : (Q : ℤ) ∣ (k : ℤ) := ⟨_,ht⟩
  exact_mod_cast hd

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

/-- A full-period minimum controls every shortcut and every 16-step incoming
source. Choose an odd departure as origin so this minimum is a multiple of Q. -/
theorem exists_origin (hc : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (he : (clock k a : ℤ)*Q = (k : ℤ)*P) :
    ∃ r < k, ∃ K : ℤ, Origin (x r) K := by
  obtain ⟨hcycle,hodd⟩ := on_clock hc ho k le_rfl
  rw [hc.closed] at hcycle
  have hpos : 0 < clock k a := by
    have h := odd_bound (x 0) (clock k a)
    rw [hodd] at h
    exact hc.length_pos.trans_le h
  have hzero : shift (x 0) (clock k a) = 0 := by
    rw [shift,hodd,mul_comm (Q : ℤ),he,mul_comm,sub_self]
  have hp : ∀ i, D (x 0) (clock k a+i) = D (x 0) i := by
    intro i
    rw [D_add,hcycle,hzero,add_zero]
  obtain ⟨d,hd,hmin⟩ := periodic_min hpos _ hp
  obtain ⟨r,hr,hq⟩ := align (Nat.le_of_dvd hc.length_pos (denominator_dvd he)) (D (x 0) d)
  obtain ⟨hrx,hrj⟩ := on_clock hc ho r hr.le
  let K := D (x 0) d - shift (x 0) (clock r a)
  have high₀ := cycle_high hc ho hnt hs
  have highr : High (x r) := hrx ▸ high_forward high₀ (clock r a)
  have hl : ∀ i, K ≤ D (x r) i := by
    intro i
    have h := hmin (clock r a+i)
    rw [D_add,hrx] at h
    exact sub_le_iff_le_add.mpr h
  refine ⟨r,hr,K,unit_mod_three hc hr,high_nonsettling highr,highr,?_,?_,hl,?_,?_⟩
  · unfold K shift
    rw [hrj]
    exact hq _
  · have hrk : clock r a ≤ clock k a :=
      sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun _ _ _ => Nat.zero_le _)
    refine ⟨clock k a+d-clock r a,?_⟩
    have ht := D_add (x 0) (clock r a) (clock k a+d-clock r a)
    rw [Nat.add_sub_of_le (by omega),hp,hrx] at ht
    exact eq_sub_of_add_eq ht.symm
  · intro i
    have h := upper_cycle hs hv hm (unit_mod_three hc hc.length_pos)
      (high_nonsettling high₀) hcycle hzero hd (clock r a+i)
    rw [b_add,hrx] at h
    unfold K
    rw [Int.cast_sub]
    linarith only [h]
  · intro i y s hy hd' he'
    exact incoming_bound hs highr (hl i) hy hd' he'

#print axioms high_nonsettling
#print axioms incoming_bound
#print axioms denominator_dvd
#print axioms exists_origin
end
end Winding.SlopeOrigin
