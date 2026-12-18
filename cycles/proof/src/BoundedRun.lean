import BoundedDates
import BoundedGain
import BoundedPlateau

/-! Prescribed translates on rays, cycles and ordinary positive returns. -/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x L u k N : ℕ} {F T : Table} {w a : ℕ → ℕ}

theorem ray_band (h : Data F T N) (hu : x%3 ≠ 0) (hf : High x)
    (hL : L ≤ 500000000) (hr : u ≤ 100000000000) (hN : q0+L+9000136 ≤ N) :
    ∃ v a ξ, Band v a ξ L u ∧ ∀ i, ∃ t, v i = shortcut^[t] x := by
  obtain ⟨d,K,hal,hb,hp⟩ := plateau h hu hf
  let y := shortcut^[d] x
  have hy : High y := high_forward hf d
  have hy' : y%3 ≠ 0 := unit_forward hu d
  obtain ⟨τ,hτ,hstep⟩ := odd_dates hy
  let c := q0-1-u
  let t := fun i : ℕ => τ (c+i)
  let v := fun i : ℕ => shortcut^[t i] y
  let a := fun i : ℕ => t (i+1) - t i
  let ξ := fun i : ℕ => b y (t i) - K
  refine ⟨v,a,ξ,⟨?_,?_⟩,?_⟩
  · intro i hi
    have hj : oddCount y (t i) = q0-1-u+i := (hτ _).1
    have hq : 1 ≤ q0 := by decide
    have hl := window_lower hy' hy hp (i := t i) (by omega)
    have hh := window_upper h hy' hy hal hb (i := t i) (by omega) (by omega)
    refine ⟨(hτ _).2,hy _,?_,?_,phase hal hr hj⟩
    · unfold ξ
      linarith only [hl]
    unfold ξ
    linarith only [hh]
  · intro i _
    unfold a v t
    rw [← Nat.add_assoc c i 1]
    exact hstep (c+i)
  intro i
  exact ⟨t i+d,by rw [Function.iterate_add_apply]⟩

theorem nonsettling_band (h : Data F T N) (hu : x%3 ≠ 0) (hn : Nonsettling x)
    (hL : L ≤ 500000000) (hr : u ≤ 100000000000) (hN : q0+L+9000136 ≤ N) :
    ∃ v a ξ, Band v a ξ L u ∧ ∀ i, ∃ t, v i = shortcut^[t] x :=
  ray_band h hu (stays_high h.floor hu hn) hL hr hN

theorem cycle_corridor (h : Data F T N) (C : Cycle k w a)
    (ho : ∀ i < k, w i % 2 = 1) (hnt : ∃ i < k, 1 < w i)
    (hL : L ≤ 500000000) (hr : u ≤ 100000000000) (hN : q0+L+9000136 ≤ N) :
    Corridor w k L u := by
  obtain ⟨v,s,ξ,hv,ht⟩ := ray_band h (unit_mod_three C C.length_pos)
    (cycle_high C ho hnt h.floor) hL hr hN
  refine ⟨v,s,ξ,hv,?_⟩
  intro i hi
  obtain ⟨t,he⟩ := ht i
  obtain ⟨j,hj,d,hd⟩ := orbit_shape C ho t
  refine ⟨j,hj,?_⟩
  have hx := (hv.1 i hi).1
  rw [he,hd] at hx ⊢
  cases d with
  | zero => simp
  | succ d => rw [pow_succ',mul_assoc] at hx; omega

theorem ordinary_corridor (h : Data F T N) {B z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hmax : ∀ t < n, ordinary^[t] z ≤ 2^B)
    (hL : L ≤ 500000000) (hu : u ≤ 100000000000) (hN : q0+L+9000136 ≤ N) :
    ∃ v a ξ, Band v a ξ L u ∧ ∀ i ≤ L, 3*v i + 1 ≤ 2^B := by
  obtain ⟨k,w,s,C,ho,hnt,_,_,ht⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨v,a,ξ,hv,hw⟩ := cycle_corridor h C ho hnt hL hu hN
  refine ⟨v,a,ξ,hv,?_⟩
  intro i hi
  obtain ⟨j,hj,he⟩ := hw i hi
  rw [he]
  by_contra! hbad
  obtain ⟨t,_,hp⟩ := Peak.ordinary_peak C ho ⟨j,hj,hbad⟩
  obtain ⟨r,hr',hr''⟩ := ht t
  rw [← hr''] at hp
  exact hp.not_ge (hmax r hr')

/-- Fixed phase j=1 for the height exponents up to 113. The endpoint is included. -/
theorem comb (h : Data F T N) {B z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hB : B ≤ 113) (hmax : ∀ t < n, ordinary^[t] z ≤ 2^B)
    (hN : 483615333368467 ≤ N) :
    ∃ v a ξ, Band v a ξ (32*(B-49)) 0 ∧ ∀ i ≤ 32*(B-49), 3*v i + 1 ≤ 2^B :=
  ordinary_corridor h hz hn hr hne hmax (by omega) (by decide) (by unfold q0; omega)

#print axioms ray_band
#print axioms nonsettling_band
#print axioms cycle_corridor
#print axioms ordinary_corridor
#print axioms comb
end
end Winding.Slope.Bounded
