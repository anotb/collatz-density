import LateWrap
import CombWindow

/-!
# A shorter conditional 112-bit window via genuine inverse paths

Each unit admits an incoming odd path preserving the unit condition.
Rebasing before the given stream allows the first alignment to start
at a negative relative odd count. The tested band is always later
than the whole added segment.
-/
namespace Winding.Slope.Bounded
open History History.OpenPath Shift Real SlopeOrigin
noncomputable section

variable {x y c t N : ℕ} {K : ℤ} {F G : Table}

private theorem strip_twos (x d : ℕ) :
    shortcut^[d] (2^d*x) = x ∧ oddCount (2^d*x) d = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : shortcut (2*(2^d*x)) = 2^d*x := by
      rw [shortcut,ite_eq_left (by omega)]
      omega
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,he,Nat.add_comm d 1,
      oddCount_add,oddCount_one,Function.iterate_one,he]
    exact ⟨ih.1,by rw [ih.2]; omega⟩

/-- One of 1 through 4 halvings supplies a preceding odd unit. -/
theorem inverse_unit (hx : x%3 ≠ 0) :
    ∃ y a, y%3 ≠ 0 ∧ y%2 = 1 ∧ 1 ≤ a ∧ a ≤ 4 ∧
      shortcut^[a] y = x ∧ oddCount y a = 1 := by
  have choice : ∃ d : ℕ, d ≤ 3 ∧ (2*(2^d*x))%3 = 1 ∧ (2*(2^d*x))%9 ≠ 1 := by
    by_cases ha : (2*x)%3 = 1 ∧ (2*x)%9 ≠ 1
    · exact ⟨0,by decide,by simpa using ha⟩
    by_cases hb : (4*x)%3 = 1 ∧ (4*x)%9 ≠ 1
    · exact ⟨1,by decide,by norm_num; omega⟩
    by_cases hc : (8*x)%3 = 1 ∧ (8*x)%9 ≠ 1
    · exact ⟨2,by decide,by norm_num; omega⟩
    exact ⟨3,by decide,by norm_num; omega⟩
  obtain ⟨d,hd,hm,hg⟩ := choice
  let v := 2^d*x
  change (2*v)%3 = 1 at hm
  change (2*v)%9 ≠ 1 at hg
  let y := (2*v-1)/3
  have hu : y%3 ≠ 0 := by unfold y; omega
  have ho : y%2 = 1 := by unfold y; omega
  have he : shortcut y = v := by
    rw [shortcut,ho,ite_eq_right (by decide)]
    unfold y
    omega
  refine ⟨y,d+1,hu,ho,by omega,by omega,?_,?_⟩
  · rw [Function.iterate_succ_apply,he]
    exact (strip_twos x d).1
  rw [Nat.add_comm,oddCount_add,oddCount_one,ho,Function.iterate_one,he]
  exact congrArg (1 + ·) (strip_twos x d).2

theorem prepend_units (hx : x%3 ≠ 0) (u : ℕ) :
    ∃ y t, y%3 ≠ 0 ∧ shortcut^[t] y = x ∧ oddCount y t = u ∧ u ≤ t ∧ t ≤ 4*u := by
  induction u with
  | zero => exact ⟨x,0,hx,rfl,by simp,le_rfl,le_rfl⟩
  | succ u ih =>
    obtain ⟨w,j,hw,hx',hn,hl,hr⟩ := ih
    obtain ⟨z,d,hz,_,hd,hd',he,hj⟩ := inverse_unit hw
    refine ⟨z,d+j,hz,?_,?_,by omega,by omega⟩
    · rw [Nat.add_comm,Function.iterate_add_apply,he,hx']
    rw [oddCount_add,he,hj,hn,Nat.add_comm]

private def Found (x : ℕ) : Prop :=
  ∃ d K, oddCount x d + q0 ≤ 15*q0 ∧ (Q:ℤ) ∣ K ∧
    b (shortcut^[d] x) 0 < (K:ℝ) + beta ∧
    ∀ j, oddCount (shortcut^[d] x) j ≤ q0 → K ≤ D (shortcut^[d] x) j

/-- Fourteen successive failures are impossible given a high enough b
at one reference date. That date may follow some of the witnesses. -/
private theorem fourteen (h : Data F G N) (hu : x%3 ≠ 0) (hf : High x)
    (hr : Ready x K c) (hc : c ≤ q0)
    (ht : (K:ℝ) - 14 + beta + eps * ((c:ℝ) + 14*q0) ≤ b x t) :
    Found x := by
  by_contra hn
  have loop (m : ℕ) (hm : m ≤ 14) : Ready x (K - m) (c+m*q0) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,sub_zero,zero_mul,add_zero] using hr
    | succ m ih =>
      rw [Nat.cast_succ,← sub_sub,Nat.succ_mul,← Nat.add_assoc]
      have hi := ih (by omega)
      apply ready_next hi (p := p0) (by decide)
      by_contra! hp
      obtain ⟨i,hi',ha,hb⟩ := rebase h hu hf hi
      apply hn
      refine ⟨i,_,?_,ha,hb,?_⟩
      · have hh := Nat.mul_le_mul_right q0 (show m ≤ 13 by omega)
        omega
      intro j hj
      have hl := hp (i+j) (by rw [oddCount_add,hi']; omega)
      rw [D_add] at hl
      omega
  obtain ⟨i,hi,hd⟩ := (loop 14 le_rfl).2
  have h₁ := loss hf (le_max_left t i)
  have h₂ := upper h hu hf (le_max_right t i)
  have hd' : (D x i:ℝ) ≤ (K:ℝ) - 14 := by exact_mod_cast hd
  have hcount : oddCount x (max t i) ≤ oddCount x t + (c + 14*q0) := by
    rcases le_total t i with hh|hh
    · rw [max_eq_right hh]; exact hi.trans (Nat.le_add_left _ _)
    rw [max_eq_left hh]; exact Nat.le_add_right _ _
  have hc' : (oddCount x (max t i):ℝ) ≤ (oddCount x t:ℝ) + ((c:ℝ) + 14*q0) := by
    exact_mod_cast hcount
  have hh := mul_le_mul_of_nonneg_left hc' (show 0 ≤ eps by norm_num [eps])
  linarith only [ht,h₁,h₂,hd',hh]

private theorem aligned_start (h : Data F G N) (hu : x%3 ≠ 0) (hf : High x)
    (hal : (Q:ℤ) ∣ K) (hb : b x 0 < (K:ℝ) + beta)
    (ht : (K:ℝ) ≤ b x t) : Found x := by
  by_cases hh : ∃ j, oddCount x j ≤ q0 ∧ D x j < K
  · obtain ⟨j,hj,hd⟩ := hh
    have hr : Ready x (K-1) q0 := by
      refine ⟨?_,j,hj,by omega⟩
      intro s
      obtain ⟨v,hv⟩ := hal
      have he : P*q0 - (Q:ℤ)*p0 = 1 := by decide
      exact ⟨v-s+p0,by linarith only [hv,he]⟩
    apply fourteen h hu hf hr le_rfl (t := t)
    rw [Int.cast_sub,Int.cast_one]
    norm_num [eps,beta,q0]
    linarith only [ht]
  refine ⟨0,K,by simp [q0],hal,hb,?_⟩
  intro j hj
  exact not_lt.mp (fun hlt => hh ⟨j,hj,hlt⟩)

/-- Use a future alignment when the initial logarithm is high, and an
earlier alignment on a genuine unit predecessor otherwise. -/
private theorem prepared (h : Data F G N) (hx : x%3 ≠ 0) (hf : High x) :
    ∃ y t, y%3 ≠ 0 ∧ High y ∧ shortcut^[t] y = x ∧ oddCount y t ≤ Q ∧ Found y := by
  obtain ⟨c,hc,hr⟩ := ready_start x
  let u := Q-c
  have hu : u+c = Q := Nat.sub_add_cancel hc.le
  by_cases hh : (D x 0:ℝ) + beta - eps*u ≤ b x 0
  · refine ⟨x,0,hx,hf,rfl,by simp,?_⟩
    apply fourteen h hx hf hr (hc.le.trans (by decide : Q ≤ q0)) (t := 0)
    have hu' : (u:ℝ) + c = Q := by exact_mod_cast hu
    norm_num [eps,q0,Q] at hh ⊢
    rw [show (Q:ℝ) = 431166034846567 by norm_num [Q]] at hu'
    linarith only [hh,hu']
  obtain ⟨y,t,hy,he,hn,_,_⟩ := prepend_units hx u
  have hfy := high_before h.floor hy he hf
  refine ⟨y,t,hy,hfy,he,by omega,?_⟩
  let K := D x 0 + shift y t
  have hal : (Q:ℤ) ∣ K := by
    obtain ⟨v,hv⟩ := hr.1 0
    have hu' : (u:ℤ) + c = Q := by exact_mod_cast hu
    unfold K shift
    rw [hn]
    refine ⟨v+t-P,?_⟩
    rw [Nat.cast_zero,mul_zero] at hv
    linarith only [hv,congrArg (P * ·) hu']
  have hb := b_add y t 0
  rw [Nat.add_zero,he] at hb
  apply aligned_start h hy hfy hal (t := t)
  · have hl := loss hfy (Nat.zero_le t)
    rw [hn,oddCount_zero,Nat.cast_zero,sub_zero] at hl
    unfold K
    rw [Int.cast_add]
    linarith only [hl,hb,not_le.mp hh]
  unfold K
  rw [Int.cast_add]
  linarith only [lower hx hf 0,hb]

/-- The index is measured on the given odd stream, starting at zero. -/
theorem band_fast {w p : ℕ → ℕ} {L u : ℕ} (h : Data F G N) (ray : Translate.Ray w p)
    (hL : L ≤ 500000000) (hr : u ≤ 100000000000) (hN : q0+L+9000136 ≤ N) :
    ∃ r, r+1 ≤ 15*q0 ∧ ∃ v a ξ, Band v a ξ L u ∧ ∀ i, v i = w (r+i) := by
  obtain ⟨x,s,hu,hf,hs,hs',d,K,hd,hal,hb,hp⟩ :=
    prepared h ray.unit (stays_high h.floor ray.unit ray.missing)
  let y := shortcut^[d] x
  have hy : High y := high_forward hf d
  have hy' : y%3 ≠ 0 := unit_forward hu d
  obtain ⟨τ,hτ,hstep⟩ := odd_dates hy
  let c := q0-1-u
  let t := fun i : ℕ => τ (c+i)
  let v := fun i : ℕ => shortcut^[t i] y
  let a := fun i : ℕ => t (i+1) - t i
  let ξ := fun i : ℕ => b y (t i) - K
  have hsep : Q < c := by unfold c q0 Q; omega
  refine ⟨oddCount x d+c - oddCount x s,?_,v,a,ξ,⟨?_,?_⟩,?_⟩
  · have : 1 ≤ q0 := by decide
    unfold c
    omega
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
  have hrank : oddCount x (d+t i) = oddCount x d + (c+i) := by
    rw [oddCount_add]
    exact congrArg (oddCount x d + ·) (hτ _).1
  have hbefore : s ≤ d+t i := by
    by_contra! hbad
    have := odd_mono x hbad.le
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hbefore
  have he : v i = shortcut^[j] (w 0) := by
    change shortcut^[t i] (shortcut^[d] x) = _
    rw [← Function.iterate_add_apply,Nat.add_comm,hj,Nat.add_comm s,
      Function.iterate_add_apply,hs]
  rw [hj,oddCount_add,hs] at hrank
  have ho : shortcut^[j] (w 0)%2 = 1 := by rw [← he]; exact (hτ _).2
  rw [he,(Comb.odd_position ray j ho).2]
  exact congrArg w (by omega)

#print axioms inverse_unit
#print axioms prepend_units
#print axioms band_fast
end
end Winding.Slope.Bounded

namespace Winding.CombLate
open Comb History History.OpenPath Shift Ordinary
open Slope.Bounded (Data band_fast q0)

variable {cut : Cuts} {age : Ages} {F : Costs} {G H : Table} {z N : ℕ} {x a : ℕ → ℕ}

abbrev short112 : ℕ := 15*q0 + T + 100000

theorem short112_value : short112 = 7254229865596261 := by decide

/-- Exclude a low ceiling using only the 100000-departure tails that start
at dates in the actual band. -/
theorem ray_window_fast (h : Data G H N) (hN : 483615333368467 ≤ N)
    (hs : Safe cut) (hf : ValidCosts F) (hc : Coverage cut F)
    (ray : Translate.Ray x a) :
    ∃ j < short112, 2^112 < 3*x j+1 := by
  obtain ⟨r,hr,v,p,ξ,hb,hv⟩ := band_fast h ray (L := T) (u := 0)
    (by decide) (by decide) (by unfold T q0; omega)
  by_contra! hmax
  have cap (i : ℕ) (hi : i ≤ T) : 3*v i+1 ≤ 2^112 := by
    rw [hv]
    exact hmax _ (by unfold short112; omega)
  have unit (i : ℕ) (_ : i ≤ T) : v i%3 ≠ 0 := by
    rw [hv]
    exact (ray.at_date _).1
  have tail (i : ℕ) (hi : i ≤ T) : ¬Clear 112 (v i) := by
    rw [hv]
    intro hclear
    obtain ⟨j,hj,hpeak⟩ := peak_of_clear (ray.tail (r+i)) h.floor hclear
    exact hpeak.not_ge (hmax (r+i+j) (by unfold short112; omega))
  obtain ⟨D,hD⟩ := of_band hb cap unit tail
  exact excluded hD hs hf hc

theorem odd_window_fast (h : Data G H N) (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hm : Marked age cut) (hf : ValidCosts F) (hc : Wrapped cut F)
    (ho : ∀ i, x i % 2 = 1) (hp : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (hn : Nonsettling (x 0)) (s : ℕ) (hs : 0 < s) :
    ∃ i, s ≤ i ∧ i < s+short112 ∧ 2^112 < 3*x i+1 := by
  obtain ⟨j,hj,hpeak⟩ := ray_window_fast h hN (ha.safe hm) hf hc.coverage
    (Translate.after_first ho hp hn s hs)
  exact ⟨s+j,by omega,by omega,hpeak⟩

/-- Odd rank is the number of earlier odd inputs. The peak occurs one
ordinary step after the selected odd input. -/
theorem wrapped_window_fast (h : Data G H N) (hN : 483615333368467 ≤ N)
    (ha : LocalAges age) (hm : Marked age cut)
    (hf : ValidCosts F) (hc : Wrapped cut F)
    (hz : 0 < z) (hn : Nonsettling z) (s : ℕ) (hs : 0 < s) :
    ∃ t, s ≤ oddVisits z t ∧ oddVisits z t < s+7254229865596261 ∧
      ordinary^[t] z % 2 = 1 ∧ 2^112 < ordinary^[t+1] z := by
  obtain ⟨x,a,ho,hp,hdate⟩ := indexed_odd_stream hz
  have hn' : Nonsettling (x 0) := by
    obtain ⟨t,ht,_⟩ := hdate 0
    rintro ⟨u,hu⟩
    exact hn ⟨u+t,by rw [Function.iterate_add_apply,ht,hu]⟩
  obtain ⟨i,hi,hj,hpeak⟩ := odd_window_fast h hN ha hm hf hc ho hp hn' s hs
  obtain ⟨t,ht,ht'⟩ := hdate i
  rw [short112_value] at hj
  refine ⟨t,by rwa [ht'],by rwa [ht'],by rw [ht,ho],?_⟩
  rw [Function.iterate_succ_apply',ht,ordinary,ho,ite_eq_right (by decide)]
  exact hpeak

#print axioms ray_window_fast
#print axioms odd_window_fast
#print axioms wrapped_window_fast
end Winding.CombLate
