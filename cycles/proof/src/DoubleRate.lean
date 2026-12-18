import BoundedRate

/-! Extending the tilted rows changes the allowable drop before the next alignment.
All scan inputs use the original ideal rows. The proof assumes no scan result. -/
namespace Winding.Slope.Bounded.DoubleRate
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

variable {x y i d j k n N c : ℕ} {K : ℤ} {F T : Table} {w a : ℕ → ℕ}

/-- H + M·(j−1) + 16 for a positive number j of drops. -/
abbrev need (j : ℕ) : ℕ := 550000000000000*j + 5500016
abbrev den (j : ℕ) : ℕ := Q + j*q0
abbrev num (j : ℕ) : ℤ := P + j*p0

theorem determinant (j : ℕ) : P * den j - (Q:ℤ) * num j = j := by
  norm_num [den,num,P,Q,q0,p0]
  ring

/-- With the current height grid this comparison holds through j=6. -/
theorem fits (j : ℕ) : need j + 120 ≤ den j ↔ j ≤ 6 := by
  unfold den need Q q0
  omega

/-- Strictly above the target level K−j, the contact still uses a covered row. -/
theorem net (hf : K - j < D x i) (hc : Below x K i y d) :
    (oddCount x i:ℤ) - oddCount y d + 16 < need j := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have h : K - j + 1 ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount x i :=
    (show K - j + 1 ≤ D x i by omega).trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left h (by decide : 0 ≤ M)
  have h₂ := hc.2
  have h₃ := floor_lift y
  unfold score at h₁ h₂
  unfold cut slope denom at h₂
  norm_num [need,budget,M] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem net_two (hf : K - 1 ≤ D x i) (hc : Below x K i y d) :
    -16 ≤ (oddCount x i:ℤ) - oddCount y d ∧
      (oddCount x i:ℤ) - oddCount y d < M + budget := by
  have hv := net (j := 2) (by omega : K - (2:ℕ) < D x i) hc
  have := odd_le y d
  have := hc.1.2.1
  unfold need at hv
  unfold M budget
  omega

/-- Leave the last contact strictly above K−j by at most 120 shortcuts.
The time bound makes the set of such contacts finite on an open ray. -/
theorem drop (h : Data F T N) (hN : need j ≤ N)
    (hu : x%3 ≠ 0) (hf : High x) (hal : (Q:ℤ) ∣ K)
    (hb : b x 0 < (K:ℝ) + beta) :
    ∃ t, oddCount x t < need j + 120 ∧ D x t ≤ K - j := by
  classical
  by_cases hz : D x 0 ≤ K - j
  · exact ⟨0,by rw [oddCount_zero]; omega,hz⟩
  have bound : ∀ t, Contact x K t → K - j < D x t → oddCount x t < need j := by
    rintro t ⟨z,d,hc⟩ hd
    have hv := net hd hc
    have := odd_le z d
    have := hc.1.2.1
    omega
  let A := (range (2*need j+x)).filter (fun t => Contact x K t ∧ K - j < D x t)
  have mem (t) : t ∈ A ↔ Contact x K t ∧ K - j < D x t := by
    rw [mem_filter,mem_range]
    exact ⟨fun v => v.2,fun v => ⟨by
      have := bound t v.1 v.2
      have := time_bound hf t
      omega,v⟩⟩
  have ne : A.Nonempty := ⟨0,(mem 0).mpr ⟨initial hu hf hb,not_le.mp hz⟩⟩
  let i := A.max' ne
  obtain ⟨hi,hd⟩ := (mem i).mp (A.max'_mem ne)
  obtain ⟨t,ht,ht',hc⟩ := next_contact h hf hal hi (by
    intro z d hzd
    have := net hd hzd
    omega)
  refine ⟨t,?_,?_⟩
  · have hi' := bound i hi hd
    have he := oddCount_add x i (t-i)
    rw [Nat.add_sub_of_le ht.le] at he
    have := odd_le (shortcut^[i] x) (t-i)
    omega
  by_contra! hbad
  exact ht.not_ge (A.le_max' _ ((mem _).mpr ⟨hc,hbad⟩))

/-- The finite drop on the original clock, including its strict deadline. -/
theorem aligned_drop (h : Data F T N) (hN : need j ≤ N)
    (hu : x%3 ≠ 0) (hf : High x) (hr : Ready x K c) :
    ∃ t, oddCount x t < c + (need j + 120) ∧ D x t ≤ K - j := by
  obtain ⟨i,hi,ha,hb⟩ := rebase h hu hf hr
  obtain ⟨t,ht,hd⟩ := drop h hN (unit_forward hu i) (high_forward hf i) ha hb
  refine ⟨i+t,?_,?_⟩
  · rw [oddCount_add,hi]
    exact Nat.add_lt_add_left ht _
  rw [D_add]
  omega

/-- The determinant preserves alignment and the drop precedes the new origin. -/
theorem advance (h : Data F T N) (hN : need j ≤ N) (hj : j ≤ 6)
    (hu : x%3 ≠ 0) (hf : High x) (hr : Ready x K c) :
    Ready x (K - j) (c + den j) := by
  obtain ⟨t,ht,hd⟩ := aligned_drop h hN hu hf hr
  refine ⟨?_,t,ht.le.trans (Nat.add_le_add_left ((fits _).mpr hj) _),hd⟩
  intro r
  obtain ⟨v,hv⟩ := hr.1 r
  refine ⟨v + num j,?_⟩
  rw [Nat.cast_add]
  linarith only [determinant j,hv]

theorem successive (h : Data F T N) (hN : need j ≤ N) (hj : j ≤ 6)
    (hu : x%3 ≠ 0) (hf : High x) :
    ∃ c < Q, ∀ m : ℕ, Ready x (D x 0 - ↑(m*j)) (c+m*den j) := by
  obtain ⟨c,hc,hr⟩ := ready_start x
  refine ⟨c,hc,?_⟩
  intro m
  induction m with
  | zero => simpa only [zero_mul,Nat.cast_zero,sub_zero,add_zero] using hr
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_add,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
    exact advance h hN hj hu hf ih

/-- Repeat enough circuits to pay for the initial phase and two extra restarts. -/
private theorem overtake {v q : ℕ} (hc : c < Q) (hk : v*q < j*k) :
    c + ((Q + 2*q)*v + 2)*q < ((Q + 2*q)*j)*k := by
  have hp := Nat.mul_le_mul_left (Q+2*q) (show v*q + 1 ≤ j*k from hk)
  linarith only [hc,hp]

private theorem endpoint (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) (hi : i ≤ n) :
    D x n ≤ D x i + 1 := by
  have hl := (lower hu hf _).trans_lt (upper h hu hf hi)
  have hreal : (D x n:ℝ) < ((D x i + 2:ℤ):ℝ) := by
    rw [Int.cast_add,Int.cast_ofNat]
    unfold beta at hl
    linarith only [hl]
  have : D x n < D x i + 2 := by exact_mod_cast hreal
  omega

private theorem contradict_drop {r v : ℕ} {a e : ℤ} (hj : 0 < j)
    (ht : a - ((r*j:ℕ):ℤ)*v ≤ e + 1) (hd : e ≤ a - ↑((r*v+2)*j)) : False := by
  rw [show (r*v+2)*j = (r*j)*v + 2*j by ring,Nat.cast_add] at hd
  rw [← Nat.cast_mul] at ht
  omega

theorem period_rate (h : Data F T N) (hN : need j ≤ N) (hj : j ≤ 6)
    (hj' : 0 < j) (hu : x%3 ≠ 0) (hf : High x) (hc : shortcut^[n] x = x)
    (ho : oddCount x n = k) (hv : (n:ℤ)*Q ≤ (k:ℤ)*P) :
    (n:ℤ)*den j ≤ (k:ℤ)*num j := by
  obtain ⟨c,hs,ha⟩ := successive h hN hj hu hf
  let v := ((k:ℤ)*P - (n:ℤ)*Q).toNat
  have he : (v:ℤ) = (k:ℤ)*P - (n:ℤ)*Q := Int.toNat_of_nonneg (sub_nonneg.mpr hv)
  have hk : j*k ≤ v*den j := by
    by_contra! hbad
    let r := Q + 2*den j
    obtain ⟨i,hi,hd⟩ := (ha (r*v+2)).2
    obtain ⟨hr,hk⟩ := circuits hc ho (r*j)
    have hle : i ≤ (r*j)*n := by
      by_contra! hlt
      have hmo := odd_mono x hlt.le
      rw [hk] at hmo
      exact (overtake hs hbad).not_ge (hmo.trans hi)
    have hend : D x ((r*j)*n) = D x 0 - ((r*j:ℕ):ℤ)*v := by
      simp only [D,hr,hk,oddCount_zero,Function.iterate_zero_apply,Nat.cast_mul,
        Nat.cast_zero,mul_zero,sub_zero,add_zero,he]
      ring
    have ht := endpoint h hu hf hle
    rw [hend] at ht
    exact contradict_drop hj' ht hd
  have hki : (j:ℤ)*k ≤ (v:ℤ)*den j := by exact_mod_cast hk
  rw [he] at hki
  norm_num [den,num,P,Q,p0,q0] at hki ⊢
  linarith only [hki]

theorem cycle_rate (h : Data F T N) (hN : need j ≤ N) (hj : j ≤ 6) (hj' : 0 < j)
    (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    (clock k a:ℤ)*den j ≤ (k:ℤ)*num j := by
  obtain ⟨hc,hk⟩ := on_clock C ho k le_rfl
  rw [C.closed] at hc
  exact period_rate h hN hj hj' (unit_mod_three C C.length_pos) (cycle_high C ho hnt h.floor)
    hc hk (mixed_rate C ho hnt h.floor (by decide) cap97 (by decide) h.front h.old)

/-- The two fractions p₀/q₀ and num j / den j still have determinant one. -/
theorem clock_pair (hj : 0 < j) (hl : (k:ℤ)*p0 < (n:ℤ)*q0)
    (hu : (n:ℤ)*den j ≤ (k:ℤ)*num j) :
    (k = den j ∧ (n:ℤ) = num j) ∨
    (den (j+1) ≤ k ∧ num (j+1) ≤ (n:ℤ)) := by
  let u := (n:ℤ)*q0 - (k:ℤ)*p0
  let v := (k:ℤ)*num j - (n:ℤ)*den j
  have hx : (k:ℤ) = den j*u + q0*v := by
    norm_num [u,v,den,num,Q,P,q0,p0]
    ring
  have hy : (n:ℤ) = num j*u + p0*v := by
    norm_num [u,v,den,num,Q,P,q0,p0]
    ring
  have ha : 1 ≤ u := by unfold u; omega
  have hb : 0 ≤ v := by unfold v; omega
  clear hl hu
  clear_value u v
  have hd : (0:ℤ) ≤ den j := by positivity
  have he : 0 ≤ num j := by unfold num P p0; positivity
  have hx' := mul_le_mul_of_nonneg_left ha hd
  have hy' := mul_le_mul_of_nonneg_left ha he
  rcases (show u = 1 ∧ v = 0 ∨ 2 ≤ u ∨ 1 ≤ v by omega) with ⟨rfl,rfl⟩|h|h
  · left
    norm_num at hx hy
    exact ⟨by exact_mod_cast hx,hy⟩
  · right
    have hx'' := mul_le_mul_of_nonneg_left h hd
    have hy'' := mul_le_mul_of_nonneg_left h he
    norm_num [den,num,Q,P,q0,p0] at hx hy hx'' hy'' ⊢
    omega
  right
  norm_num [den,num,Q,P,q0,p0] at hx hy hx' hy' ⊢
  omega

private theorem lower_clock (C : Cycle k w a) :
    (k:ℤ)*p0 < (clock k a:ℤ)*q0 := by
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  exact lower_rate C (by decide)
    (show (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 by linarith only [hu₂,hl₃])

/-- Any positive return, with repetitions included. -/
theorem ordinary_pair (h : Data F T N) (hN : need j ≤ N) (hj : j ≤ 6) (hj' : 0 < j)
    {z : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    (Ordinary.oddVisits z n = den j ∧ (n:ℤ) = den j + num j) ∨
    (den (j+1) ≤ Ordinary.oddVisits z n ∧ num (j+1) ≤ (n:ℤ) - Ordinary.oddVisits z n ∧
      (den (j+1):ℤ) + num (j+1) ≤ n) := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  have hp := clock_pair hj' (lower_clock C) (cycle_rate h hN hj hj' C ho hnt)
  omega

/-- The extended run can use the same table and the ideal continuation of row t. -/
theorem full_rate (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1)
    (hnt : ∃ i < k, 1 < w i) (hs : SmallDescent 48) (hv : Valid 16 F)
    (hm : Mixed 97 Q F) (ht : LocalValid T) (hg : Rows F T 1100000006000017) :
    (clock k a:ℤ)*1398396683579133 ≤ (k:ℤ)*2216406304605754 :=
  cycle_rate (j := 2) ⟨hs,hv,hm,ht,hg⟩ (by decide) (by decide) (by decide) C ho hnt

abbrev peak2 : ℕ := 1737590498684898999982649175760

theorem cycle_bounds (h : Data F T N) (hN : 1100000005500016 ≤ N)
    (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    ((k = 1398396683579133 ∧ clock k a = 2216406304605754) ∨
      (1882012007945416 ≤ k ∧ 2982918458500411 ≤ clock k a ∧
        4864930466445827 ≤ k+clock k a)) ∧
    ∃ t < k + clock k a, peak2 < ordinary^[t] (w 0) := by
  have hr := cycle_rate (j := 2) h hN (by decide) (by decide) C ho hnt
  have hp := clock_pair (by decide) (lower_clock C) hr
  norm_num [den,num,P,Q,q0,p0] at hp
  have hk : 2048 ≤ k := by omega
  refine ⟨by omega,Peak.ordinary_peak C ho (Peak.peak_departure C
    (departure_floor C ho hnt h.floor) hk (by decide) hr ?_)⟩
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  norm_num [peak2,den,num,P,Q,p0,q0]
  linarith only [hu₂,hl₃]

/-- The first permitted ordinary length or the next lower bounds, plus a peak
strictly inside this traversal. No least-period hypothesis is needed. -/
theorem ordinary_bounds (h : Data F T N) (hN : 1100000005500016 ≤ N)
    {z : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ((Ordinary.oddVisits z n = 1398396683579133 ∧ n = 3614802988184887) ∨
      (1882012007945416 ≤ Ordinary.oddVisits z n ∧
        2982918458500411 ≤ n - Ordinary.oddVisits z n ∧ 4864930466445827 ≤ n)) ∧
    ∃ t < n, peak2 < ordinary^[t] z := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,htrace⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨hp,t,_,ht⟩ := cycle_bounds h hN C ho hnt
  obtain ⟨i,hi,hi'⟩ := htrace t
  exact ⟨by omega,i,hi,by rw [hi']; exact ht⟩

#print axioms determinant
#print axioms fits
#print axioms net
#print axioms net_two
#print axioms drop
#print axioms aligned_drop
#print axioms advance
#print axioms successive
#print axioms period_rate
#print axioms cycle_rate
#print axioms clock_pair
#print axioms ordinary_pair
#print axioms full_rate
#print axioms cycle_bounds
#print axioms ordinary_bounds
end
end Winding.Slope.Bounded.DoubleRate
