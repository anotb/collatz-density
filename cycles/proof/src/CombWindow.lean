import CombCut

/-!
# Ordinary peaks in consecutive windows of odd departures

The phase and the cut use at most wordSpan + stop B odd inputs.
Restart the clearance at its midpoint. The remaining 100000 odd
departures suffice even if every one of the shortcuts is odd.
-/
namespace Winding.Comb
open History History.OpenPath Shift Translate Ordinary Finset

variable {B z n k : ℕ} {x a : ℕ → ℕ}

theorem peak_of_clear (r : Ray x a) (hs : SmallDescent 48) (hc : Clear B (x 0)) :
    ∃ j < 100000, 2^B < 3*x j + 1 := by
  obtain ⟨s,hs',h⟩ := hc
  rcases h with low | ⟨ho,high⟩
  · exact (low.not_ge (stays_high hs r.unit r.missing s)).elim
  · rw [(odd_position r s ho).2] at high
    exact ⟨_,(odd_bound _ _).trans_lt hs',high⟩

theorem ray_peak (r : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hc : Covered B) :
    ∃ j < span B, 2^B < 3*x j+1 := by
  obtain ⟨i,hi,hr⟩ := translated r hs hm (d := stop B) (by unfold stop; omega) 2
  by_contra! h
  have hcap (s : ℕ) (hs' : s ≤ stop B) : 3*x (i+s)+1 ≤ 2^B :=
    h (i+s) (by unfold span; omega)
  have hr' : Run (fun s => x (i+s)) 0 (stop B) 2 1.000001 := by
    intro t ht
    rw [zero_add]
    exact hr t ht
  obtain ⟨D,H⟩ := strip_of_run (r.tail i) hs hB hcap hr'
  obtain ⟨u,hu,hclear⟩ := H.clear hc
  obtain ⟨j,hj,hpeak⟩ := peak_of_clear ((r.tail i).tail u) hs hclear
  exact hpeak.not_ge (h (i+(u+j)) (by unfold span; omega))

theorem odd_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hc : Covered B)
    (ho : ∀ i, x i % 2 = 1) (ha : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (hn : Nonsettling (x 0)) (s : ℕ) (hs' : 0 < s) :
    ∃ i, s ≤ i ∧ i < s+span B ∧ 2^B < 3*x i+1 := by
  obtain ⟨j,hj,hp⟩ := ray_peak (after_first ho ha hn s hs') hs hm hB hc
  exact ⟨s+j,by omega,by omega,hp⟩

private theorem visits_add (x i j : ℕ) :
    oddVisits x (i+j) = oddVisits x i + oddVisits (ordinary^[i] x) j := by
  unfold oddVisits
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [Nat.add_comm i t,Function.iterate_add_apply]

private theorem strip_even (hz : 0 < z) :
    ∃ d y : ℕ, y%2 = 1 ∧ 2^d*y = z ∧ ordinary^[d] z = y ∧ oddVisits z d = 0 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases ho : z%2 = 1
    · exact ⟨0,z,ho,by simp,rfl,by simp [oddVisits]⟩
    have he : z%2 = 0 := by omega
    have ha : ordinary z = z/2 := by rw [ordinary,ite_eq_left he]
    obtain ⟨d,y,hy,hh,ht,hv⟩ := ih (z/2) (by omega) (by omega)
    refine ⟨d+1,y,hy,?_,?_,?_⟩
    · rw [pow_succ',mul_assoc,hh]; omega
    · rw [Function.iterate_succ_apply,ha,ht]
    · rw [Nat.add_comm,visits_add,Function.iterate_one,ha,hv]
      simp [oddVisits,he]

/-- A stream beginning at the very first odd input, with index counted on
the original ordinary orbit. -/
theorem indexed_odd_stream (hz : 0 < z) :
    ∃ x a : ℕ → ℕ, (∀ i, x i%2 = 1) ∧ (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧
      ∀ i, ∃ t, ordinary^[t] z = x i ∧ oddVisits z t = i := by
  obtain ⟨d,w,hw,_,hw',hd⟩ := strip_even hz
  have next (u : ℕ) := strip_even (show 0 < 3*u+1 by omega)
  choose b f hf eq ht hv using next
  let x := fun i : ℕ => f^[i] w
  have he (i : ℕ) : x (i+1) = f (x i) := Function.iterate_succ_apply' _ _ _
  have ho (i : ℕ) : x i%2 = 1 := by
    cases i with
    | zero => exact hw
    | succ i => rw [he]; exact hf _
  refine ⟨x,fun i => b (x i),ho,fun i => by rw [he]; exact eq _,?_⟩
  intro i
  induction i with
  | zero => exact ⟨d,hw',hd⟩
  | succ i ih =>
    obtain ⟨t,h₁,h₂⟩ := ih
    have hs : ordinary^[1] (x i) = 3*x i+1 := by
      rw [Function.iterate_one,ordinary,ho i,ite_eq_right (by decide)]
    refine ⟨t+(1+b (x i)),?_,?_⟩
    · rw [Nat.add_comm t,Function.iterate_add_apply,h₁,Nat.add_comm 1,
        Function.iterate_add_apply,hs,ht,he]
    · rw [visits_add,h₂,h₁,visits_add,hs,hv]
      simp [oddVisits,ho i]

/-- Index s counts earlier odd inputs, beginning at zero. The peak is the
ordinary step immediately following the selected odd input. -/
theorem ordinary_window (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hc : Covered B) (hz : 0 < z) (hn : Nonsettling z)
    (s : ℕ) (hs' : 0 < s) :
    ∃ t, s ≤ oddVisits z t ∧ oddVisits z t < s+span B ∧
      ordinary^[t] z % 2 = 1 ∧ 2^B < ordinary^[t+1] z := by
  obtain ⟨x,a,ho,ha,hdate⟩ := indexed_odd_stream hz
  have hn' : Nonsettling (x 0) := by
    obtain ⟨t,ht,_⟩ := hdate 0
    rintro ⟨u,hu⟩
    exact hn ⟨u+t,by rw [Function.iterate_add_apply,ht,hu]⟩
  obtain ⟨i,hi,hj,hp⟩ := odd_window hs hm hB hc ho ha hn' s hs'
  obtain ⟨t,ht,ht'⟩ := hdate i
  refine ⟨t,by rwa [ht'],by rwa [ht'],by rw [ht,ho],?_⟩
  rw [Function.iterate_succ_apply',ht,ordinary,ho,ite_eq_right (by decide)]
  exact hp

private theorem periodic_nonsettling (hn : 0 < n) (hr : ordinary^[n] z = z)
    (he : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) : Nonsettling z := by
  rintro ⟨s,hs⟩
  have hper : Function.IsPeriodicPt ordinary n z := hr
  have hu : ordinary^[n - s%n] 1 = z := by
    rw [← hs,← hper.iterate_mod_apply s,← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt s hn).le,hr]
  have trivialOrbit (j : ℕ) : ordinary^[j] 1 = 1 ∨ ordinary^[j] 1 = 2 ∨ ordinary^[j] 1 = 4 := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  have ht := trivialOrbit (n - s%n)
  rw [hu] at ht
  omega

theorem ordinary_cycle (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hc : Covered B) (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (he : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 2^B < ordinary^[t] z := by
  obtain ⟨t,_,_,_,hp⟩ := ordinary_window hs hm hB hc hz
    (periodic_nonsettling hn hr he) 1 (by decide)
  have hper : Function.IsPeriodicPt ordinary n z := hr
  exact ⟨(t+1)%n,Nat.mod_lt _ hn,by rwa [hper.iterate_mod_apply]⟩

theorem odd_cycle (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (hB : B ≤ 109) (hc : Covered B) (v : Cycle k x a)
    (ho : ∀ i < k, x i%2 = 1) (hnt : ∃ i < k, 1 < x i) :
    ∃ i < k, 2^B < 3*x i+1 := by
  have hk := v.length_pos
  have hf := departure_floor v ho hnt hs 0 hk
  have hn : Nonsettling (x 0) :=
    periodic_nonsettling (by omega : 0 < k+clock k a) (ordinary_returns v ho) (by omega)
  let y := fun i => x (i%k)
  let b := fun i => a (i%k)
  have hy (i : ℕ) : y i%2 = 1 := ho _ (Nat.mod_lt _ hk)
  have hb (i : ℕ) : 2^b i*y (i+1) = 3*y i+1 := by
    have hs' := v.step (i%k) (Nat.mod_lt _ hk)
    unfold b y
    rw [← Nat.mod_add_mod i k 1]
    rcases lt_or_eq_of_le (show i%k+1 ≤ k from Nat.mod_lt i hk) with ht | ht
    · rwa [Nat.mod_eq_of_lt ht]
    · rw [ht,Nat.mod_self]
      rwa [ht,v.closed] at hs'
  obtain ⟨i,_,_,hp⟩ := odd_window hs hm hB hc hy hb (by simpa [y] using hn) 1 (by decide)
  exact ⟨i%k,Nat.mod_lt _ hk,hp⟩

#print axioms peak_of_clear
#print axioms ray_peak
#print axioms odd_window
#print axioms indexed_odd_stream
#print axioms ordinary_window
#print axioms ordinary_cycle
#print axioms odd_cycle
end Winding.Comb
