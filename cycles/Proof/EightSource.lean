module

public import Proof.EightCap

@[expose] public section

/-! Only sources in the basin of the hypothesized cycle are needed. -/
namespace Winding.Slope.Bounded.Eight
open History History.OpenPath Shift Real Local
noncomputable section

variable {x y z i j k n u b r N : ℕ} {a : ℤ} {F T : Table}

theorem circuits (hc : shortcut^[n] x = x) (ho : oddCount x n = k) (r : ℕ) :
    shortcut^[r*n] x = x ∧ oddCount x (r*n) = r*k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Function.iterate_add_apply,hc,Nat.add_comm (r*n) n,
      oddCount_add,hc,ho,Nat.add_comm k (oddCount x (r*n))]
    exact ⟨ih.1,congrArg (· + k) ih.2⟩

def Basin (x y : ℕ) : Prop := 0 < y ∧ ∃ s, shortcut^[s] y = x

def Tall (x : ℕ) : Prop :=
  ∀ i z d : ℕ, z%3 ≠ 0 → shortcut^[d] z = shortcut^[i] x → 2^64 ≤ z

theorem Tall.forward (ht : Tall x) (i : ℕ) : Tall (shortcut^[i] x) := by
  intro j z d hz he
  exact ht (j+i) z d hz (by rw [Function.iterate_add_apply]; exact he)

private theorem basin_forward (hc : shortcut^[n] x = x) (hn : 0 < n)
    (hb : Basin x y) (i : ℕ) : Basin x (shortcut^[i] y) := by
  obtain ⟨hy,d,hd⟩ := hb
  have hil : i ≤ i*n := Nat.le_mul_of_pos_right i hn
  refine ⟨positive_iterates hy i,i*n+d-i,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),Function.iterate_add_apply,hd]
  exact (circuits hc rfl i).1

private theorem basin_crossing (hc : shortcut^[n] x = x)
    (hk : 3^oddCount x n < 2^n) (hb : Basin x y) :
    ∃ t, 0 < t ∧ 3^oddCount y t < 2^t := by
  obtain ⟨_,d,hd⟩ := hb
  have h : (1:ℝ) < 2^n / 3^oddCount x n :=
    (one_lt_div (by positivity)).mpr (by exact_mod_cast hk)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((3:ℝ)^oddCount y d) h
  rw [div_pow,lt_div_iff₀ (by positivity), ← pow_mul, ← pow_mul] at hr
  have hp : 3^oddCount y d * 3^(oddCount x n*r) < (2:ℕ)^(n*r) := by exact_mod_cast hr
  have hh : 3^oddCount y (d+r*n) < (2:ℕ)^(d+r*n) := by
    rw [oddCount_add,hd,(circuits hc rfl r).2,pow_add, Nat.mul_comm r (oddCount x n)]
    exact hp.trans_le (Nat.pow_le_pow_right (by decide)
      (show n*r ≤ d+r*n by rw [Nat.mul_comm n r]; omega))
  refine ⟨d+r*n,?_,hh⟩
  by_contra! hl
  rw [show d+r*n=0 by omega,oddCount_zero,pow_zero,pow_zero] at hh
  omega

private theorem tiny (s : ℕ) : shortcut^[s] 1 ≤ 2 ∧ 0 < shortcut^[s] 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    rcases (show shortcut^[s] 1 = 1 ∨ shortcut^[s] 1 = 2 by omega) with h|h <;> rw [h] <;> decide

/-- A low basin minimum would eventually have negative coefficient drift.
A drop at any time then suffices, with no requirement on the first date. -/
def ConditionalDescent64 : Prop :=
  ∀ y, 1 < y → y < 2^64 → ∀ t, 0 < t → 3^oddCount y t < (2:ℕ)^t →
    ∃ i, shortcut^[i] y < y

theorem of_descent (small : SmallDescent 64) : SmallDescent 48 ∧ ConditionalDescent64 := by
  constructor
  · intro y hy hu ho
    exact small y hy (by omega) ho
  intro y hy hu _ _ _
  by_cases h : y % 2 = 0
  · refine ⟨1,?_⟩
    rw [Function.iterate_one,shortcut,ite_eq_left h]
    omega
  exact small y hy hu (by omega)

/-- Descent is needed only at the least positive integer feeding the cycle. -/
theorem tall_cycle (small : ConditionalDescent64) (hf : High x)
    (hn : 0 < n) (hc : shortcut^[n] x = x) (hk : 3^oddCount x n < 2^n) : Tall x := by
  classical
  have hx : 2^48 ≤ x := hf 0
  have h : ∃ y, Basin x y := ⟨x,by omega,0,rfl⟩
  let y := Nat.find h
  have hb : Basin x y := Nat.find_spec h
  have hy : 1 < y := by
    obtain ⟨hp,d,hd⟩ := hb
    by_contra! hh
    rw [show y=1 by omega] at hd
    have := tiny d
    omega
  have ht : 2^64 ≤ y := by
    obtain ⟨t,ht,hc'⟩ := basin_crossing hc hk hb
    by_contra! hv
    obtain ⟨i,hi⟩ := small y hy (by omega) t ht hc'
    exact hi.not_ge (Nat.find_min' h (basin_forward hc hn hb i))
  intro i z d hz he
  have hi : i ≤ i*n := Nat.le_mul_of_pos_right i hn
  have hr : Basin x z := by
    refine ⟨by omega,i*n-i+d,?_⟩
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hi]
    exact (circuits hc rfl i).1
  exact ht.trans (Nat.find_min' h hr)

theorem source_octave {q : ℕ} (hq : 0 < q) (hu : u < 2^128) (hm : Mantissa q r u)
    (he : decode (sample u b) = z) (hl : 2^64 ≤ z) (hh : z < 2^105+3) :
    63 ≤ b ∧ b < 104 := by
  have hlo : 2^127 ≤ u := by
    by_contra! h
    have hp : u^q < (2^127:ℕ)^q :=
      Nat.pow_lt_pow_left h hq.ne'
    rw [← pow_mul] at hp
    exact hp.not_ge ((Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right (127*q) r)).trans hm.2)
  unfold decode sample at he
  constructor
  · by_contra! h
    have hp : u/2^(120-b) ≤ (2^128-1)/2^58 :=
      (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)).trans
        (Nat.div_le_div_right (by omega))
    omega
  by_contra! h
  have hp : (2^127:ℕ)/2^16 ≤ u/2^(120-b) :=
    (Nat.div_le_div_right hlo).trans
      (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
  omega

def Rows8 (F T : Table) : Prop :=
  ∀ t : ℕ, first ≤ t → t < stop → ∃ u < 2^128, Mantissa denom8.toNat (row8 t) u ∧
    ∀ b, 63 ≤ b → b < 104 → LocalCell F T (sample u b)

theorem no_source8 (hs : SmallDescent 48) (hv : Valid 16 F) (htab : LocalValid T)
    (hg : Rows8 F T) (hz : z%3 ≠ 0) (hf : High z) (ht : 2^64 ≤ z)
    (ha : hgt denom8 z < a) (hw : Strong120 numer denom8 a z)
    (hrw : ∀ r : ℕ, (r:ℤ) < denom8 → ((r:ℤ)-a)%denom8 = 0 →
      ∃ t, first ≤ t ∧ t < stop ∧ row8 t = r) : False := by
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

end
end Winding.Slope.Bounded.Eight
