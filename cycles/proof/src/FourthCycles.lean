import FourthRows

/-!
# Return clocks at the fourth slope

The two determinant coordinates classify the short returns. This needs
the 48-bit descent floor and the two types of grid, without any assumption
on first descent times for small inputs.
-/
namespace Winding.SlopeProducts.Fourth
open Shift History History.OpenPath Slope.Bounded Real

variable {N z n k t : ℕ} {F T : Table}

def AtFourth (k n : ℕ) : Prop :=
  (k = 2365627332311699 ∧ n = 6115057944706767) ∨
  (2849242656677982 ≤ k ∧ 4515942766289725 ≤ n-k ∧ 7365185422967707 ≤ n)

def ShortList (k n : ℕ) : Prop :=
  (k = 2365627332311699 ∧ n = 6115057944706767) ∨
  (k = 2849242656677982 ∧ n = 7365185422967707) ∨
  (k = 3332857981044265 ∧ n = 8615312901228647) ∨
  (k = 3816473305410548 ∧ n = 9865440379489587)

/-- Invert two neighbouring fractions with determinant one. -/
theorem coordinates (h₁ : (k:ℤ) * 766512153894657 < (t:ℤ) * 483615324366283)
    (h₂ : (t:ℤ) * 2365627332311699 ≤ (k:ℤ) * 3749430612395068) :
    ∃ u v : ℕ, 1 ≤ u ∧
      k = 2365627332311699*u + 483615324366283*v ∧
      t = 3749430612395068*u + 766512153894657*v := by
  let u := (t:ℤ)*483615324366283 - (k:ℤ)*766512153894657
  let v := (k:ℤ)*3749430612395068 - (t:ℤ)*2365627332311699
  have hu : 1 ≤ u := by unfold u; omega
  have hv : 0 ≤ v := by unfold v; omega
  have hk : (k:ℤ) = 2365627332311699*u + 483615324366283*v := by
    unfold u v
    ring
  have ht : (t:ℤ) = 3749430612395068*u + 766512153894657*v := by
    unfold u v
    ring
  clear h₁ h₂
  clear_value u v
  exact ⟨u.toNat,v.toNat,by omega,by omega,by omega⟩

/-- Here t is the number of halvings and k the number of odd inputs. -/
theorem return_coordinates (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ u v : ℕ, 1 ≤ u ∧
      Ordinary.oddVisits z n = 2365627332311699*u + 483615324366283*v ∧
      n = 6115057944706767*u + 1250127478260940*v := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,_⟩ := Ordinary.traversal hz hn hr hne
  obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
  have hl : (k:ℤ) * 766512153894657 < (clock k a:ℤ) * 483615324366283 := by
    apply lower_rate C (by decide)
    norm_num
    linarith only [hu₂,hl₃]
  have hu := DoubleRate.cycle_rate (j := 4) h hN (by decide) (by decide) C ho hnt
  norm_num [DoubleRate.den,DoubleRate.num,P,Q,q0,p0] at hu
  obtain ⟨u,v,hu,hk,ht⟩ := coordinates hl hu
  exact ⟨u,v,hu,hodd.trans hk,by omega⟩

theorem ordinary_bound (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    AtFourth (Ordinary.oddVisits z n) n := by
  obtain ⟨u,v,hu,hk,he⟩ := return_coordinates h hN hz hn hr hne
  unfold AtFourth
  by_cases hv : v = 0 ∧ u = 1 <;> omega

theorem period_floor (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    6115057944706767 ≤ n := by
  rcases ordinary_bound h hN hz hn hr hne with h|h <;> omega

/-- Two positive returns would cost twice the minimum. -/
theorem primitive (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hs : n < 12230115889413534) :
    ∀ d : ℕ, 0 < d → d < n → ordinary^[d] z ≠ z := by
  intro d hd hd' hreturn
  have hr' : ordinary^[n-d] z = z := by
    have he := hr
    rw [← Nat.sub_add_cancel hd'.le, Function.iterate_add_apply, hreturn] at he
    exact he
  have h₁ := period_floor h hN hz hd hreturn hne
  have h₂ := period_floor h hN hz (by omega) hr' hne
  omega

/-- Four candidate count pairs, with no repeats or shorter subreturns. -/
theorem short_returns (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4)
    (hs : n ≤ 10^16) :
    ShortList (Ordinary.oddVisits z n) n ∧
    ∀ d : ℕ, 0 < d → d < n → ordinary^[d] z ≠ z := by
  refine ⟨?_,primitive h hN hz hn hr hne (by omega)⟩
  obtain ⟨u,v,hu,hk,he⟩ := return_coordinates h hN hz hn hr hne
  have hu' : u = 1 := by omega
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  unfold ShortList
  rcases hv with hv|hv|hv|hv <;> omega

/-- A separate peak consequence from the slope alone. It needs no late windows. -/
theorem slope_peak (h : Data F T N) (hN : 2200000005500016 ≤ N)
    (hz : 0 < z) (hn : 0 < n)
    (hr : ordinary^[n] z = z) (hne : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∃ t < n, 3678618867223154031561811338773 < ordinary^[t] z := by
  obtain ⟨k,w,a,C,ho,hnt,hodd,he,htrace⟩ := Ordinary.traversal hz hn hr hne
  have hk : 2048 ≤ k := by
    rcases ordinary_bound h hN hz hn hr hne with h|h <;> omega
  have hu := DoubleRate.cycle_rate (j := 4) h hN (by decide) (by decide) C ho hnt
  have hp : ∃ i < k, 3678618867223154031561811338773 < 3*w i + 1 := by
    refine Peak.peak_departure C (departure_floor C ho hnt h.floor) hk (by decide) hu ?_
    obtain ⟨_,hu₂,hl₃,_⟩ := log_intervals
    norm_num [DoubleRate.den,DoubleRate.num,P,Q,q0,p0]
    linarith only [hu₂,hl₃]
  obtain ⟨t,_,ht⟩ := Peak.ordinary_peak C ho hp
  obtain ⟨i,hi,hi'⟩ := htrace t
  exact ⟨i,hi,by rw [hi']; exact ht⟩

#print axioms coordinates
#print axioms return_coordinates
#print axioms ordinary_bound
#print axioms period_floor
#print axioms primitive
#print axioms short_returns
#print axioms slope_peak
end Winding.SlopeProducts.Fourth
