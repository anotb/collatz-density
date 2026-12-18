import EightRate

/-!
# Switching before the end of the fifth interval

Let L be the first physical row on the new slope. Earlier covered contacts
use at most L+15 on the old slope. Requiring 0 < L and L+120 ≤ seam lets
the same contact transfer at or before the previously proved crossover.
-/
namespace Winding.Slope.Bounded.Eight
open History History.OpenPath Shift Real Finset SlopeOrigin Local
noncomputable section

variable {x y z i j d k n N c r L : ℕ} {K a : ℤ} {F T : Table}

def RowsFrom (L : ℕ) (F T : Table) : Prop :=
  ∀ t : ℕ, L ≤ t → t < stop → ∃ u < 2^128, Mantissa denom8.toNat (row8 t) u ∧
    ∀ b, 63 ≤ b → b < 104 → LocalCell F T (sample u b)

theorem no_source_from (hs : SmallDescent 48) (hv : Valid 16 F) (htab : LocalValid T)
    (hg : RowsFrom L F T) (hz : z%3 ≠ 0) (hf : High z) (ht : 2^64 ≤ z)
    (ha : hgt denom8 z < a) (hw : Strong120 numer denom8 a z)
    (hrw : ∀ r : ℕ, (r:ℤ) < denom8 → ((r:ℤ)-a)%denom8 = 0 →
      ∃ t, L ≤ t ∧ t < stop ∧ row8 t = r) : False := by
  obtain ⟨b,r,_,_,hr,hm,hu⟩ :=
    source hs denom8_pos cap106 (by decide) hz hf ha hw
  obtain ⟨t,ht₁,ht₂,he⟩ := hrw r hr hm
  obtain ⟨u,hlim,hm',hc⟩ := hg t ht₁ ht₂
  rw [he] at hm'
  obtain ⟨⟨hdec,_,hpassed⟩,hi⟩ := hu u hm'
  obtain ⟨hb,hb'⟩ := source_octave (q := denom8.toNat) (by decide) hlim hm' hdec ht
    (integer_cap hz hf ha hw)
  obtain ⟨n,_,hn,ha'⟩ := hc b hb hb'
  have hd : Cleared (sample u b) := by
    apply ha'
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hpassed 16 n F (by decide) le_rfl hn hv
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    rw [hdec]
    have ho : z%2 = 1 := by rw [← hdec]; unfold decode; omega
    have hi' : Upper denom8 a z 0 (Shift.initial (digit (sample u b))) := by
      simpa only [Upper,coeff,offset,oddCount_zero,pow_zero,Nat.cast_one,Nat.cast_zero,
        one_mul,add_zero] using hi
    exact device hs denom8_pos growth hz ho hf hw htab hn (by omega) hi' rfl
  obtain ⟨j,_,hj⟩ := hd
  rw [hdec] at hj
  exact hj.not_ge (hf j)

private theorem least_from (hc : Contact8 x K i) :
    ∃ z d, Below8 x K i z d ∧ ∀ y s, Below8 x K i y s → size z d ≤ size y s := by
  classical
  have ex : ∃ k, ∃ z d, Below8 x K i z d ∧ size z d = k := by
    obtain ⟨z,d,h⟩ := hc
    exact ⟨_,z,d,h,rfl⟩
  obtain ⟨z,d,h,e⟩ := Nat.find_spec ex
  exact ⟨z,d,h,fun y s hy => e ▸ Nat.find_min' ex ⟨y,s,hy,rfl⟩⟩

private theorem height_from (h : Below8 x K i z d) : hgt denom8 z < pt8 x K i z d := by
  have hc := h.2
  unfold score at hc
  unfold pt8
  omega

private theorem before_from (h : Below8 x K i z d)
    (hm : ∀ y s, Below8 x K i y s → size z d ≤ size y s)
    (hj : j ≤ d) {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ j)
    (ht : size y s < size z j) (he : shortcut^[s] y = shortcut^[j] z) :
    pt8 x K i z d + numer * oddCount z j - denom8*j ≤
        score (hgt denom8) numer denom8 y s := by
  let r := d-j
  have hr : j+r = d := by unfold r; omega
  have hp : Path 16 (shortcut^[i] x) y (s+r) := by
    have hd := h.1.2.1
    refine ⟨hy,by omega,?_⟩
    rw [Nat.add_comm,Function.iterate_add_apply,he,← Function.iterate_add_apply,
        Nat.add_comm r j,hr,h.1.2.2]
  have hearly : size y (s+r) < size z d := by
    rw [← hr, size_add y, size_add z, he]
    omega
  by_contra! hn
  apply hearly.not_ge
  refine hm y (s+r) ⟨hp,?_⟩
  unfold pt8 at hn
  rw [← hr,oddCount_add,he.symm,Nat.cast_add,Nat.cast_add] at hn
  rw [score_add]
  linarith only [hn]

private theorem after_from (h : Below8 x K i z d)
    (hl : ∀ t > i, t ≤ i+120 → ¬ Contact8 x K t) (hj : d < j) (hwin : j ≤ 120)
    {s : ℕ} (hy : y%3 ≠ 0) (hs : s ≤ 16) (he : shortcut^[s] y = shortcut^[j] z) :
    pt8 x K i z d + numer * oddCount z j - denom8*j ≤
        score (hgt denom8) numer denom8 y s := by
  let r := j-d
  have hr : d+r = j := by unfold r; omega
  have hp : Path 16 (shortcut^[i+r] x) y s := by
    refine ⟨hy,hs,?_⟩
    rw [he,← hr,Nat.add_comm d r,Function.iterate_add_apply,h.1.2.2,
      ← Function.iterate_add_apply,Nat.add_comm r i]
  by_contra! hn
  refine hl (i+r) (by omega) (by omega) ⟨y,s,hp,?_⟩
  unfold pt8 cut8 at hn
  rw [← hr,oddCount_add z,h.1.2.2,Nat.cast_add,Nat.cast_add] at hn
  unfold cut8
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hn]


private theorem row_from (hal : (Q:ℤ) ∣ K) (hc : Below8 x K i z d)
    (hl : L ≤ oddCount x i) (hd : K-8 < D x i)
    (hr : (r:ℤ) < denom8) (hm : ((r:ℤ)-pt8 x K i z d)%denom8=0) :
    ∃ t, L ≤ t ∧ t < stop ∧ row8 t = r := by
  let v := (oddCount x i:ℤ) - oddCount z d
  have hv : v+16 < (stop:ℤ) := ceiling8 hd hc
  have hl' : (L:ℤ) ≤ v+16 := by
    have := odd_le z d
    have := hc.1.2.1
    unfold v
    omega
  let t := (v+16).toNat
  have ht : (t:ℤ)-16 = v := by unfold t; omega
  refine ⟨t,by omega,by omega,?_⟩
  obtain ⟨e,he⟩ := hal
  have heq : pt8 x K i z d = (intercept + numer*v) + denom8 * (e-i+d) := by
    unfold pt8 cut8
    rw [he,show denom8 = scale * Q by decide]
    unfold v
    ring
  obtain ⟨c,hc'⟩ := Int.dvd_of_emod_eq_zero hm
  have h₂ : intercept + numer*v = (r:ℤ) + denom8 * (-(e-i+d)-c) := by
    rw [mul_sub denom8, mul_neg]
    linarith only [heq,hc']
  unfold row8
  rw [ht,h₂,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hr,
    Int.toNat_natCast]

theorem next_from (h : Data F T N) (hg : RowsFrom L F T) (hf : High x) (ht : Tall x)
    (hal : (Q:ℤ) ∣ K) (hi : Contact8 x K i)
    (hl : L ≤ oddCount x i) (hd : K-8 < D x i) :
    ∃ t > i, t ≤ i+120 ∧ Contact8 x K t := by
  by_contra! hn
  obtain ⟨z,d,hc,hmin⟩ := least_from hi
  have hz := hc.1.1
  have high := high_before h.floor hz hc.1.2.2 (high_forward hf i)
  have hw : Strong120 numer denom8 (pt8 x K i z d) z := by
    intro j hjb y s hy hD hj hs he
    rcases le_or_gt j d with j0|j1
    · exact before_from hc hmin j0 hy hj hs he
    · exact after_from hc hn j1 hjb hy hD he
  exact no_source_from h.floor h.front h.plane hg hz high (ht i z d hz hc.1.2.2)
    (height_from hc) hw (fun _ hr hm => row_from hal hc hl hd hr hm)

private theorem count_from (hi : i < j) (hj : j ≤ i+120) (x : ℕ) :
    oddCount x j ≤ oddCount x i + 120 := by
  have he := oddCount_add x i (j-i)
  rw [Nat.add_sub_of_le hi.le] at he
  have := odd_le (shortcut^[i] x) (j-i)
  omega

theorem change_at (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam)
    (hf : High x) (hal : (Q:ℤ) ∣ K) (h₀ : Contact x K 0) :
    ∃ i, L ≤ oddCount x i ∧ oddCount x i ≤ seam ∧ Contact8 x K i := by
  classical
  let C := (range (2*L+x)).filter (fun t => Contact x K t ∧ oddCount x t < L)
  have mem (t) : t ∈ C ↔ Contact x K t ∧ oddCount x t < L := by
    rw [mem_filter,mem_range]
    exact ⟨fun p => p.2,fun p => ⟨by have := time_bound hf t; omega,p⟩⟩
  have ne : C.Nonempty := ⟨0,(mem 0).mpr ⟨h₀,by rw [oddCount_zero]; exact hL.1⟩⟩
  let i := C.max' ne
  obtain ⟨hi,hb⟩ := (mem i).mp (C.max'_mem ne)
  obtain ⟨t,hti,htu,ht⟩ := next_contact h hf hal hi (by
    intro z d _
    omega)
  have hl : L ≤ oddCount x t := by
    by_contra! hlt
    exact hti.not_ge (C.le_max' _ ((mem _).mpr ⟨ht,hlt⟩))
  have hu : oddCount x t ≤ seam := by
    have := count_from hti htu x
    omega
  obtain ⟨z,d,hz⟩ := ht
  exact ⟨t,hl,hu,z,d,transfer hz hu⟩

theorem drop_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) (hal : (Q:ℤ) ∣ K)
    (hb : b x 0 < (K:ℝ)+beta) :
    ∃ i, oddCount x i < period ∧ D x i ≤ K-8 := by
  classical
  obtain ⟨i,hi,hi',hc⟩ := change_at h hN hL hf hal (initial hu hf hb)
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
  obtain ⟨v,hv,hv',hw⟩ := next_from h hg hf ht hal hc' (hi.trans (odd_mono x hti)) ht'
  have hvb : oddCount x v < period := by
    have hp := bound t hc' ht'
    have := count_from hv hv' x
    unfold stop at hp
    unfold period
    omega
  refine ⟨v,hvb,?_⟩
  by_contra! hvd
  exact hv.not_ge (C.le_max' _ ((mem _).mpr ⟨hti.trans hv.le,hw,hvd⟩))


theorem advance_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) (hr : Ready x K c) :
    Ready x (K-8) (c+period) := by
  obtain ⟨i,hi,hal,hb⟩ := rebase h hu hf hr
  obtain ⟨j,hj,hd⟩ := drop_from h hN hL hg (unit_forward hu i) (high_forward hf i)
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

theorem successive_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) :
    ∃ c < Q, ∀ m : ℕ, Ready x (D x 0 - ↑(m*8)) (c+m*period) := by
  obtain ⟨c,hc,hr⟩ := ready_start x
  refine ⟨c,hc,?_⟩
  intro m
  induction m with
  | zero => simpa only [zero_mul,Nat.cast_zero,sub_zero,add_zero] using hr
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_add,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
    exact advance_from h hN hL hg hu hf ht ih


/-- Repeat enough circuits to pay for the initial phase and two extra restarts. -/
private theorem overtake_from {v q : ℕ} (hc : c < Q) (hk : v*q < j*k) :
    c + ((Q + 2*q)*v + 2)*q < ((Q + 2*q)*j)*k := by
  have hp := Nat.mul_le_mul_left (Q+2*q) (show v*q + 1 ≤ j*k from hk)
  linarith only [hc,hp]

private theorem endpoint_from (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x) (hi : i ≤ n) :
    D x n ≤ D x i + 1 := by
  have hl := (lower hu hf _).trans_lt (upper h hu hf hi)
  have hreal : (D x n:ℝ) < ((D x i + 2:ℤ):ℝ) := by
    rw [Int.cast_add,Int.cast_ofNat]
    unfold beta at hl
    linarith only [hl]
  have : D x n < D x i + 2 := by exact_mod_cast hreal
  omega

private theorem contradict_from {r v : ℕ} {a e : ℤ} (hj : 0 < j)
    (ht : a - ((r*j:ℕ):ℤ)*v ≤ e + 1) (hd : e ≤ a - ↑((r*v+2)*j)) : False := by
  rw [show (r*v+2)*j = (r*j)*v + 2*j by ring,Nat.cast_add] at hd
  rw [← Nat.cast_mul] at ht
  omega

theorem rate_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (ht : Tall x) (hu : x%3 ≠ 0) (hf : High x) (hc : shortcut^[n] x = x)
    (ho : oddCount x n = k) (hv : (n:ℤ)*Q ≤ (k:ℤ)*P) :
    (n:ℤ)*period ≤ (k:ℤ)*steps := by
  obtain ⟨c,hs,ha⟩ := successive_from h hN hL hg hu hf ht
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
      exact (overtake_from hs hbad).not_ge (hmo.trans hi)
    have hend : D x ((r*8)*n) = D x 0 - ((r*8:ℕ):ℤ)*v := by
      simp only [D,hr,hk,oddCount_zero,Function.iterate_zero_apply,Nat.cast_mul,
        Nat.cast_zero,mul_zero,sub_zero,add_zero,he]
      ring
    have ht := endpoint_from h hu hf hle
    rw [hend] at ht
    exact contradict_from (by decide : 0 < 8) ht hd
  have hki : (8:ℤ)*k ≤ (v:ℤ)*period := by exact_mod_cast hk
  rw [he] at hki
  norm_num [period,steps,P,Q] at hki ⊢
  linarith only [hki]


private theorem positive_from (ho : x%2 = 1) (ht : 0 < n) : 0 < Shift.offset x n := by
  induction n with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp [Shift.offset,ho]
    | succ t =>
      rw [Shift.offset]
      have := ih (by omega)
      positivity

variable {w a₁ : ℕ → ℕ}

theorem cycle_rate_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (small : ConditionalDescent64)
    (C : Cycle k w a₁) (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i) :
    (clock k a₁:ℤ)*period ≤ (k:ℤ)*steps := by
  obtain ⟨hc,hk⟩ := on_clock C ho k le_rfl
  rw [C.closed] at hc
  have hf := cycle_high C ho hnt h.floor
  have hn : 0 < clock k a₁ := by
    have := odd_le (w 0) (clock k a₁)
    have := C.length_pos
    omega
  have hc' : 3^oddCount (w 0) (clock k a₁) < 2^clock k a₁ := by
    have he := affine (w 0) (clock k a₁)
    rw [hc] at he
    have := positive_from (ho 0 C.length_pos) hn
    by_contra! hbad
    have := Nat.mul_le_mul_right (w 0) hbad
    omega
  exact rate_from h hN hL hg (tall_cycle small hf hn hc hc') (unit_mod_three C C.length_pos)
    hf hc hk (mixed_rate C ho hnt h.floor (by decide) cap97 (by decide) h.front h.old)

theorem ordinary_from (h : Data F T N) (hN : L+16 ≤ N) (hL : 0 < L ∧ L+120 ≤ seam) (hg : RowsFrom L F T)
    (small : ConditionalDescent64)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    4300088629776831 ≤ Ordinary.oddVisits z n ∧
    6815479227973696 ≤ n - Ordinary.oddVisits z n ∧ 11115567857750527 ≤ n := by
  obtain ⟨k,w,a₁,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  have hl : (k:ℤ)*p0 < (clock k a₁:ℤ)*q0 := by
    obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
    exact lower_rate C (by decide)
      (show (766512153894657 : ℝ) * log 2 ≤ 483615324366283 * log 3 by
        linarith only [hu₂,hl₃])
  have hp := DoubleRate.clock_pair (j := 8) (by decide) hl (cycle_rate_from h hN hL hg small C ho hnt)
  norm_num [DoubleRate.den,DoubleRate.num,P,Q,q0,p0] at hp
  omega

#print axioms no_source_from
#print axioms next_from
#print axioms change_at
#print axioms drop_from
#print axioms advance_from
#print axioms successive_from
#print axioms rate_from
#print axioms cycle_rate_from
#print axioms ordinary_from
end
end Winding.Slope.Bounded.Eight


