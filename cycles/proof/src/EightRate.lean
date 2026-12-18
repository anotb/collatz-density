import EightContact

/-!
# An eight-level drop by composing two different slopes

The coarse height, alignment and circuit argument use the DoubleRate
conventions. Only the suffix uses the new grid.
-/
namespace Winding.Slope.Bounded.Eight
open History History.OpenPath Shift Real Finset SlopeOrigin
noncomputable section

variable {x z i j d k n N c : ℕ} {K : ℤ} {F T : Table} {w a : ℕ → ℕ}

private theorem advance_count (hi : i < j) (hj : j ≤ i+120) (x : ℕ) :
    oddCount x j ≤ oddCount x i + 120 := by
  have he := oddCount_add x i (j-i)
  rw [Nat.add_sub_of_le hi.le] at he
  have := odd_le (shortcut^[i] x) (j-i)
  omega

theorem change_slope (h : Data F T N) (hN : oldEnd ≤ N)
    (hf : High x) (hal : (Q:ℤ) ∣ K) (h₀ : Contact x K 0) :
    ∃ i, first ≤ oddCount x i ∧ oddCount x i ≤ seam ∧ Contact8 x K i := by
  classical
  let C := (range (2*first+x)).filter (fun t => Contact x K t ∧ oddCount x t < first)
  have mem (t) : t ∈ C ↔ Contact x K t ∧ oddCount x t < first := by
    rw [mem_filter,mem_range]
    exact ⟨fun p => p.2,fun p => ⟨by have := time_bound hf t; omega,p⟩⟩
  have ne : C.Nonempty := ⟨0,(mem 0).mpr ⟨h₀,by rw [oddCount_zero]; decide⟩⟩
  let i := C.max' ne
  obtain ⟨hi,hb⟩ := (mem i).mp (C.max'_mem ne)
  obtain ⟨t,hti,htu,ht⟩ := next_contact h hf hal hi (by
    intro z d _
    unfold first at hb
    unfold oldEnd at hN
    omega)
  have hl : first ≤ oddCount x t := by
    by_contra! hlt
    exact hti.not_ge (C.le_max' _ ((mem _).mpr ⟨ht,hlt⟩))
  have hu : oddCount x t ≤ seam := by
    have := advance_count hti htu x
    unfold first at hb
    unfold seam
    omega
  obtain ⟨z,d,hz⟩ := ht
  exact ⟨t,hl,hu,z,d,transfer hz hu⟩

theorem drop8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) (hal : (Q:ℤ) ∣ K)
    (hb : b x 0 < (K:ℝ)+beta) :
    ∃ i, oddCount x i < period ∧ D x i ≤ K-8 := by
  classical
  obtain ⟨i,hi,hi',hc⟩ := change_slope h hN hf hal (initial hu hf hb)
  by_cases hd : D x i ≤ K-8
  · exact ⟨i,hi'.trans_lt (by decide),hd⟩
  have bound : ∀ t, Contact8 x K t → K-8 < D x t → oddCount x t < stop := by
    rintro t ⟨z,d,hz⟩ hdt
    have he := ceiling8 hdt hz
    have := odd_le z d
    have := hz.1.2.1
    omega
  let C := (range (2*stop+x)).filter (fun t => i ≤ t ∧ Contact8 x K t ∧ K-8 < D x t)
  have mem (t) : t ∈ C ↔ i ≤ t ∧ Contact8 x K t ∧ K-8 < D x t := by
    rw [mem_filter,mem_range]
    constructor
    · exact fun p => p.2
    rintro ⟨h₁,h₂,h₃⟩
    have := time_bound hf t
    have := bound t h₂ h₃
    exact ⟨by omega,h₁,h₂,h₃⟩
  have ne : C.Nonempty := ⟨i,(mem _).mpr ⟨le_rfl,hc,not_le.mp hd⟩⟩
  let t := C.max' ne
  obtain ⟨hti,hc',ht'⟩ := (mem t).mp (C.max'_mem ne)
  obtain ⟨v,hv,hv',hw⟩ := next8 h hg hf ht hal hc' (hi.trans (odd_mono x hti)) ht'
  have hvb : oddCount x v < period := by
    have hp := bound t hc' ht'
    have := advance_count hv hv' x
    unfold stop at hp
    unfold period
    omega
  refine ⟨v,hvb,?_⟩
  by_contra! hvd
  exact hv.not_ge (C.le_max' _ ((mem _).mpr ⟨hti.trans hv.le,hw,hvd⟩))


theorem advance8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) (hr : Ready x K c) :
    Ready x (K-8) (c+period) := by
  obtain ⟨i,hi,hal,hb⟩ := rebase h hu hf hr
  obtain ⟨j,hj,hd⟩ := drop8 h hN hg (unit_forward hu i) (high_forward hf i)
    (ht.forward i) hal hb
  refine ⟨?_,i+j,?_,?_⟩
  · intro r
    obtain ⟨v,hv⟩ := hr.1 r
    refine ⟨v+steps,?_⟩
    rw [Nat.cast_add]
    norm_num [steps,period,P,Q] at hv ⊢
    linarith only [hv]
  · rw [oddCount_add,hi]
    omega
  rw [D_add]
  omega

theorem successive8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) :
    ∃ c < Q, ∀ m : ℕ, Ready x (D x 0 - ↑(m*8)) (c+m*period) := by
  obtain ⟨c,hc,hr⟩ := ready_start x
  refine ⟨c,hc,?_⟩
  intro m
  induction m with
  | zero => simpa only [zero_mul,Nat.cast_zero,sub_zero,add_zero] using hr
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_add,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
    exact advance8 h hN hg hu hf ht ih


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

theorem rate8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (ht : Tall x) (hu : x%3 ≠ 0) (hf : High x) (hc : shortcut^[n] x = x)
    (ho : oddCount x n = k) (hv : (n:ℤ)*Q ≤ (k:ℤ)*P) :
    (n:ℤ)*period ≤ (k:ℤ)*steps := by
  obtain ⟨c,hs,ha⟩ := successive8 h hN hg hu hf ht
  let v := ((k:ℤ)*P - (n:ℤ)*Q).toNat
  have he : (v:ℤ) = (k:ℤ)*P - (n:ℤ)*Q := Int.toNat_of_nonneg (sub_nonneg.mpr hv)
  have hk : 8*k ≤ v*period := by
    by_contra! hbad
    let r := Q + 2*period
    obtain ⟨i,hi,hd⟩ := (ha (r*v+2)).2
    obtain ⟨hr,hk⟩ := circuits hc ho (r*8)
    have hle : i ≤ (r*8)*n := by
      by_contra! hlt
      have hmo := odd_mono x hlt.le
      rw [hk] at hmo
      exact (overtake hs hbad).not_ge (hmo.trans hi)
    have hend : D x ((r*8)*n) = D x 0 - ((r*8:ℕ):ℤ)*v := by
      simp only [D,hr,hk,oddCount_zero,Function.iterate_zero_apply,Nat.cast_mul,
        Nat.cast_zero,mul_zero,sub_zero,add_zero,he]
      ring
    have ht := endpoint h hu hf hle
    rw [hend] at ht
    exact contradict_drop (by decide : 0 < 8) ht hd
  have hki : (8:ℤ)*k ≤ (v:ℤ)*period := by exact_mod_cast hk
  rw [he] at hki
  norm_num [period,steps,P,Q] at hki ⊢
  linarith only [hki]


private theorem positive_offset (ho : x%2 = 1) (ht : 0 < n) : 0 < Shift.offset x n := by
  induction n with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp [Shift.offset,ho]
    | succ t =>
      rw [Shift.offset]
      have := ih (by omega)
      positivity

theorem cycle_rate8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (small : ConditionalDescent64)
    (C : Cycle k w a) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    (clock k a:ℤ)*period ≤ (k:ℤ)*steps := by
  obtain ⟨hc,hk⟩ := on_clock C ho k le_rfl
  rw [C.closed] at hc
  have hf := cycle_high C ho hnt h.floor
  have hn : 0 < clock k a := by
    have := odd_le (w 0) (clock k a)
    have := C.length_pos
    omega
  have hc' : 3^oddCount (w 0) (clock k a) < 2^clock k a := by
    have he := affine (w 0) (clock k a)
    rw [hc] at he
    have := positive_offset (ho 0 C.length_pos) hn
    by_contra! hbad
    have := Nat.mul_le_mul_right (w 0) hbad
    omega
  exact rate8 h hN hg (tall_cycle small hf hn hc hc') (unit_mod_three C C.length_pos)
    hf hc hk (mixed_rate C ho hnt h.floor (by decide) cap97 (by decide) h.front h.old)

theorem ordinary8 (h : Data F T N) (hN : oldEnd ≤ N) (hg : Rows8 F T)
    (small : ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  have hl : (k:ℤ)*p0 < (clock k a:ℤ)*q0 := by
    obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
    exact lower_rate C (by decide)
      (show (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 by
        linarith only [hu₂,hl₃])
  have hp := DoubleRate.clock_pair (j := 8) (by decide) hl (cycle_rate8 h hN hg small C ho hnt)
  norm_num [DoubleRate.den,DoubleRate.num,P,Q,q0,p0] at hp
  omega

#print axioms change_slope
#print axioms drop8
#print axioms advance8
#print axioms successive8
#print axioms rate8
#print axioms cycle_rate8
#print axioms ordinary8
end
end Winding.Slope.Bounded.Eight
