import BoundedClock

/-! The first alignment costs at most Q−1 odd dates. Later alignments cost Q1. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x n k N : ℕ} {w a : ℕ → ℕ} {F T : Table}

theorem successive (h : Data F T N) (hN : 550000005500016 ≤ N)
    (hu : x%3 ≠ 0) (hf : High x) :
    ∃ c < Q, ∀ m : ℕ, Ready x (D x 0 - m) (c+m*Q1) := by
  obtain ⟨c,hc,hr⟩ := ready_start x
  refine ⟨c,hc,?_⟩
  intro m
  induction m with
  | zero => simpa only [Nat.cast_zero,sub_zero,zero_mul,add_zero] using hr
  | succ m ih =>
    obtain ⟨i,hi,ha,hb⟩ := rebase h hu hf ih
    obtain ⟨t,ht,hd⟩ := drop h hN (unit_forward hu i) (high_forward hf i) ha hb
    rw [Nat.cast_succ,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
    refine ready_next ih (p := P1) (by decide) ⟨i+t,?_,?_⟩
    · rw [oddCount_add,hi]
      exact Nat.add_le_add_left (ht.trans (by decide : 550000005500136 ≤ Q1)) _
    rw [D_add]
    omega

theorem circuits (hc : shortcut^[n] x = x) (ho : oddCount x n = k) (r : ℕ) :
    shortcut^[r*n] x = x ∧ oddCount x (r*n) = r*k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Function.iterate_add_apply,hc,Nat.add_comm (r*n) n,
      oddCount_add,hc,ho,Nat.add_comm k (oddCount x (r*n))]
    exact ⟨ih.1,congrArg (· + k) ih.2⟩

private abbrev reps : ℕ := 2260728753272267

/-- The endpoint comparison is integral. The slack beta is strictly less than two. -/
theorem period_rate (h : Data F T N) (hN : 550000005500016 ≤ N)
    (hu : x%3 ≠ 0) (hf : High x) (hc : shortcut^[n] x = x) (ho : oddCount x n = k)
    (hv : (n:ℤ)*Q ≤ (k:ℤ)*P) :
    (n:ℤ)*Q1 ≤ (k:ℤ)*P1 := by
  obtain ⟨c,hs,ha⟩ := successive h hN hu hf
  let v := ((k:ℤ)*P - (n:ℤ)*Q).toNat
  have he : (v:ℤ) = (k:ℤ)*P - (n:ℤ)*Q := Int.toNat_of_nonneg (sub_nonneg.mpr hv)
  have hk : k ≤ v*Q1 := by
    by_contra! hbad
    obtain ⟨i,hi,hd⟩ := (ha (reps*v+2)).2
    obtain ⟨hr,hk⟩ := circuits hc ho reps
    have hj : i ≤ reps*n := by
      by_contra! hlt
      have hmo := odd_mono x hlt.le
      rw [hk] at hmo
      unfold Q at hs
      simp only [reps,Q1] at hi hbad hmo
      omega
    have hend : D x (reps*n) = D x 0 - (reps:ℤ)*v := by
      simp only [D,hr,hk,oddCount_zero,Function.iterate_zero_apply,Nat.cast_mul,
        Nat.cast_zero,mul_zero,sub_zero,add_zero,he]
      ring
    have hl := (lower hu hf _).trans_lt (upper h hu hf hj)
    have hlt : D x (reps*n) ≤ D x i + 1 := by
      have hreal : (D x (reps*n):ℝ) < ((D x i + 2:ℤ):ℝ) := by
        rw [Int.cast_add,Int.cast_ofNat]
        unfold beta at hl
        linarith only [hl]
      have : D x (reps*n) < D x i + 2 := by exact_mod_cast hreal
      omega
    rw [hend] at hlt
    rw [Nat.cast_add,Nat.cast_mul] at hd
    omega
  have hki : (k:ℤ) ≤ (v:ℤ)*Q1 := by exact_mod_cast hk
  rw [he] at hki
  norm_num [P,Q,P1,Q1] at hki ⊢
  linarith only [hki]

theorem cycle_rate (h : Data F T N) (hN : 550000005500016 ≤ N)
    (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    (clock k a:ℤ)*Q1 ≤ (k:ℤ)*P1 := by
  obtain ⟨hc,hj⟩ := on_clock C ho k le_rfl
  rw [C.closed] at hc
  exact period_rate h hN (unit_mod_three C C.length_pos) (cycle_high C ho hnt h.floor)
    hc hj (mixed_rate C ho hnt h.floor (by decide) cap97 (by decide) h.front h.old)

theorem full_rate (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1)
    (hnt : ∃ i < k, 1 < w i) (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (ht : LocalValid T) (hg : LocalMixed F T) :
    (clock k a:ℤ)*914781359212850 ≤ (k:ℤ)*1449894150711097 :=
  cycle_rate (N := count) ⟨hs,hv,hm,ht,hg⟩ (by decide) C ho hnt

/-- The exact Farey alternative, retaining repeated traversals. -/
theorem clock_pair (hl : (k:ℤ)*p0 < (n:ℤ)*q0)
    (hu : (n:ℤ)*Q1 ≤ (k:ℤ)*P1) :
    (k = 914781359212850 ∧ n = 1449894150711097) ∨
    (1398396683579133 ≤ k ∧ 2216406304605754 ≤ n ∧ 3614802988184887 ≤ k+n) := by
  let u := (n:ℤ)*q0 - (k:ℤ)*p0
  let v := (k:ℤ)*P1 - (n:ℤ)*Q1
  have hx : (k:ℤ) = Q1*u + q0*v := by
    norm_num [u,v,q0,p0,Q1,P1]
    ring
  have hy : (n:ℤ) = P1*u + p0*v := by
    norm_num [u,v,q0,p0,Q1,P1]
    ring
  have ha : 1 ≤ u := by unfold u; omega
  have hb : 0 ≤ v := by unfold v; omega
  clear hl hu
  clear_value u v
  norm_num [p0,q0,P1,Q1] at hx hy
  rcases (show u = 1 ∧ v = 0 ∨ 2 ≤ u ∨ 1 ≤ v by omega) with ⟨rfl,rfl⟩|h|h <;> omega

abbrev peakLimit : ℕ := 1032894234233834536877092828827

theorem cycle_peak (h : Data F T N) (hN : 550000005500016 ≤ N)
    (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    ((k = 914781359212850 ∧ clock k a = 1449894150711097) ∨
      (1398396683579133 ≤ k ∧ 2216406304605754 ≤ clock k a ∧
       3614802988184887 ≤ k+clock k a)) ∧
    ∃ t < k + clock k a, peakLimit < ordinary^[t] (w 0) := by
  have hr := cycle_rate h hN C ho hnt
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  have hlow : (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 := by
    linarith only [hu₂,hl₃]
  have hl : (k:ℤ)*p0 < (clock k a:ℤ)*q0 := lower_rate C (by decide) hlow
  have hp := clock_pair hl hr
  have hk : 2048 ≤ k := by omega
  refine ⟨hp,Peak.ordinary_peak C ho (Peak.peak_departure C
    (departure_floor C ho hnt h.floor) hk (by decide) hr ?_)⟩
  norm_num [peakLimit,Q1,P1]
  linarith only [hu₂,hl₃]

theorem ordinary_bounds (h : Data F T N) (hN : 550000005500016 ≤ N)
    {z : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    (((Ordinary.oddVisits z n = 914781359212850) ∧ n = 2364675509923947) ∨
      (1398396683579133 ≤ Ordinary.oddVisits z n ∧
       2216406304605754 ≤ n - Ordinary.oddVisits z n ∧ 3614802988184887 ≤ n)) ∧
    ∃ t < n, peakLimit < ordinary^[t] z := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,htrace⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨hp,t,_,ht⟩ := cycle_peak h hN C ho hnt
  obtain ⟨j,hj,hj'⟩ := htrace t
  exact ⟨by omega,j,hj,by rw [hj']; exact ht⟩

#print axioms successive
#print axioms period_rate
#print axioms cycle_rate
#print axioms full_rate
#print axioms clock_pair
#print axioms cycle_peak
#print axioms ordinary_bounds
end
end Winding.Slope.Bounded
