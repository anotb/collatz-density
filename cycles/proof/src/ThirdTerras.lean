import ThirdRows
import DoubleTerras

/-!
A third strip of the existing comparison permits a starting level two units
above the old contact price. Combining double and triple resets yields
the next finite-endpoint bound under explicit return hypotheses.
-/
namespace Winding.History.OpenPath.Reset.Three
open Slope SlopeOrigin Shift Real Two Finset
noncomputable section

abbrev thrice : ℤ := 1650000005500000

structure Further (n : ℕ) (J : ℕ → ℕ) (D : ℕ → ℤ)
    (C : ℤ → ℤ → ℕ → Prop) : Prop extends Two.Longer n J D C where
  bound₃ : ∀ (L a : ℤ) (i : ℕ), i ≤ n → L - 2 ≤ D i → C L a i → a + J i < thrice + 16
  fine₃ : ∀ (L a : ℤ) (i : ℕ), i+4096 ≤ n → Aligned L a → L - 2 ≤ D i → 0 ≤ a + J i →
    C L a i → ∃ j > i, j ≤ i+120 ∧ C L a j

variable {w n N i y d : ℕ} {L a : ℤ} {s : ℝ}

private theorem high_part (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w) (hi : i+4096 ≤ n) :
    ∀ j ≤ 4096, 2^60 ≤ shortcut^[j] (shortcut^[i] w) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact (show 2^60 ≤ (2:ℕ)^64 by decide).trans (hf _ (by omega))

theorem enter_high (hw : w%3 ≠ 0)
    (hs : s = (M:ℝ) * (log ((w:ℝ)-3/2)/ell - B w))
    (ha : s < 2*(M:ℝ) + budget - a) : OnLine w (B w + 2) a 0 := by
  refine ⟨w,0,⟨hw,by decide,rfl⟩,?_⟩
  simp only [score,oddCount_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero]
  apply Int.floor_lt.mpr
  have hr : (denom:ℝ) * log ((w:ℝ)-3/2) / log 2 = M * (log ((w:ℝ)-3/2) / ell) := by
    rw [ell,denom,Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
    ring
  rw [hr,line,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  rw [hs,mul_sub] at ha
  refine (sub_lt_iff_lt_add.mp ha).trans_eq ?_
  ring

theorem net₃ (hl : L - 2 ≤ D w i) (hc : Short.Below w (line L a) i y d) :
    a + oddCount w i - oddCount y d < thrice := by
  have hb := best_le (hgt Q) P (Q:ℤ) hc.1
  have hd : L - 2 ≤ score (hgt Q) P (Q:ℤ) y d + (Q:ℤ)*i - P * oddCount w i :=
    hl.trans (sub_le_sub_right (add_le_add_left hb _) _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by decide : 0 ≤ M)
  have h₃ := hc.2
  unfold score at h₁ h₃
  unfold line Slope.slope denom at h₃
  have hf : thrice = 2*M + budget := by decide
  linarith only [h₁,h₃,floor_lift y,hf]

/-- Only the translated offset at the current date is converted to a natural. -/
theorem fine_step₃ (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (hf : ∀ t ≤ n, 2^64 ≤ shortcut^[t] w)
    (hi : i+4096 ≤ n) (ha : Aligned L a) (hl : L - 2 ≤ D w i)
    (hslot : 0 ≤ a + oddCount w i) (hc : OnLine w L a i) :
    ∃ j > i, j ≤ i+120 ∧ OnLine w L a j := by
  let u := shortcut^[i] w
  let b := (a + oddCount w i).toNat
  let S := line L a + Slope.slope * oddCount w i - denom * i
  have hb : (b:ℤ) = a + oddCount w i := Int.toNat_of_nonneg hslot
  have hal : (S - (budget + Slope.slope*b)) % denom = 0 := by
    obtain ⟨r,hr⟩ := ha
    rw [hb]
    refine Int.emod_eq_zero_of_dvd ⟨r-i,?_⟩
    unfold S line Slope.slope denom
    linarith only [congrArg (M * ·) hr]
  have he (y d : ℕ) : Short.Below u S 0 y d ↔ Short.Below w (line L a) i y d := by
    simp only [Short.Below,Function.iterate_zero_apply,oddCount_zero,Nat.cast_zero,
      mul_zero,add_zero,sub_zero,u,S]
  have first : Short.Contact u S 0 := by
    obtain ⟨y,d,h⟩ := hc
    exact ⟨y,d,(he y d).mpr h⟩
  have hpart : ∀ j ≤ 0+4096, 2^60 ≤ shortcut^[j] u := high_part hf hi
  obtain ⟨j,hj,hj',y,d,hpath,hprice⟩ :=
    Short.certified (D := 4096) (by decide) rows hpart hal first (by
      intro y d h
      have hr := net₃ hl ((he y d).mp h)
      unfold thrice at hr
      rw [oddCount_zero]
      omega)
  refine ⟨i+j,by omega,by omega,y,d,?_,?_⟩
  · rw [Nat.add_comm i j,Function.iterate_add_apply]
    exact hpath
  unfold S u at hprice
  rw [oddCount_add,Nat.cast_add,Nat.cast_add]
  linarith only [hprice]

theorem further (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (hw : w%3 ≠ 0)
    (hf : ∀ i ≤ n, 2^64 ≤ shortcut^[i] w) :
    Further n (oddCount w) (D w) (OnLine w) := by
  refine ⟨Two.longer scan rows (by omega) hw hf,?_,fun _ _ _ => fine_step₃ rows hN hf⟩
  intro L a i _ hl hc
  obtain ⟨y,d,hc⟩ := hc
  have h₁ := net₃ hl hc
  have h₃ := (odd_bound y d).trans hc.1.2.1
  omega

abbrev period₃ : ℤ := 1882012007945416

def High (n : ℕ) (J : ℕ → ℕ) (C : ℤ → ℤ → ℕ → Prop) (L a : ℤ) : Prop :=
  Aligned L a ∧ ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ thrice ∧ C L a i

variable {k v u : ℕ} {K : ℤ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop} {Z R : ℝ}

theorem raise_active (h : Active n J C L a) : High n J C L a := by
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := h
  exact ⟨ha,t,ht,h₀,h₁.trans (by decide),hc⟩

theorem align_up (h : Aligned L a) : Aligned (L+2) (a+period₂) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v-2216406304605754,?_⟩
  norm_num [P,Q,period₂] at hv ⊢
  omega

theorem align_three (h : Aligned L a) : Aligned (L-3) (a-period₃) := by
  have h' := align_below (align_two h)
  rw [show L-2-1 = L-3 by omega, show a-period₂-q = a-period₃ by
    unfold period₂ q period₃
    omega] at h'
  exact h'

/-- Choose the last contact whose odd count is within the transition bound.
If no drop occurred and enough dates remained, the next contact would still
be within the bound. -/
theorem Further.stop₃ (h : Further n J D C) (hs : High n J C L a) :
    ∃ i ≤ n, 0 ≤ a + J i ∧ a + J i ≤ thrice+136 ∧ C L a i ∧
      (D i < L - 2 ∨ n < i+4096) := by
  classical
  obtain ⟨ha,t,ht,h₀,h₁,hc⟩ := hs
  let U := (range (n+1)).filter (fun i =>
    0 ≤ a + J i ∧ a + J i ≤ thrice+136 ∧ C L a i)
  have hU : U.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,by omega,hc⟩⟩
  let i := U.max' hU
  have hi : i ∈ U := U.max'_mem hU
  obtain ⟨hi',hlo,hhi,hit⟩ := mem_filter.mp hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi')
  refine ⟨i,hin,hlo,hhi,hit,?_⟩
  by_contra! hn
  have hn' := h.bound₃ _ _ _ hin hn.1 hit
  obtain ⟨j,hj,hj',hnext⟩ := h.fine₃ _ _ _ hn.2 ha hn.1 hlo hit
  have hmono := h.mono hj.le
  have hcount := h.count _ _ hj.le
  have hjU : j ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,hnext⟩
  exact hj.not_ge (U.le_max' j hjU)

theorem Further.triple (h : Further n J D C) (hs : High n J C L a)
    (hroom : 4216 ≤ a-period₃ + J n) : Started n J C (L-3) (a-period₃) := by
  obtain ⟨i,hi,_,hcount,_,hd⟩ := h.stop₃ hs
  have hsep : thrice+136 < period₃ := by decide
  have := h.count _ _ hi
  exact h.wait_for (align_three hs.1) hroom hi (by omega) (by omega)

theorem Further.triples (h : Further n J D C) (hs : Active n J C L a) (b : ℕ)
    (hroom : 4216 ≤ a - period₃*b + J n) :
    Active n J C (L-3*b) (a-period₃*b) := by
  induction b with
  | zero => simpa only [Nat.cast_zero,sub_zero,mul_zero] using hs
  | succ b ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub] at hroom
    rw [Nat.cast_succ,mul_add,mul_one,← sub_sub,mul_add,mul_one,← sub_sub]
    have hp : 0 < period₃ := by decide
    exact lift_entry (h.triple (raise_active (ih (by omega))) hroom)

theorem Further.shift (h : Further n J D C) (hs : Active n J C L a) (b d : ℕ)
    (hroom : 4216 ≤ a - (period₂*d + period₃*b) + J n) :
    Active n J C (L-(2*d + 3*b:ℤ)) (a-(period₂*d+period₃*b)) := by
  have hb : 0 ≤ period₃*b := mul_nonneg (by decide) (by omega)
  rw [← sub_sub] at hroom
  rw [← sub_sub,← sub_sub]
  exact h.triples (h.toLonger.pairs hs d (by omega)) b hroom

def Slots (k v b d : ℕ) : Prop :=
  (v:ℤ)-1 = 2*d + 3*(b:ℤ) ∧ (k:ℤ) - Q - q = period₂*d + period₃*b

theorem slots (hk : k = 431166034846567*u + 483615324366283*v)
    (h : 2*u ≤ v+1) (h' : v+2 ≤ 3*u) : ∃ b d : ℕ, Slots k v b d := by
  refine ⟨v+1-2*u, 3*u-v-2,?_⟩
  unfold Slots period₂ period₃ Q q
  omega

/-- The same list of shifts is used from each of three different entries. -/
theorem Further.translate (h : Further n J D C)
    {b d : ℕ} (slots : Slots k v b d) {j c : ℤ}
    (hs : Active n J C (K+j) (a+c))
    (hroom : 4216 ≤ Two.offset a k + q + c + J n) :
    Active n J C (K-v+1+j) (Two.offset a k + q + c) := by
  obtain ⟨hv,hk⟩ := slots
  have he : Two.offset a k + q + c = a+c-(period₂*d + period₃*b) := by
    unfold Two.offset
    omega
  have hl : K-v+1+j = K+j-(2*d+3*b:ℤ) := by omega
  rw [he] at hroom
  rw [he,hl]
  exact h.shift hs b d hroom

theorem first_cost (h : Further n J D C)
    (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (ht : Active n J C (K-v+1) (Two.offset a k + q)) :
    Z < (budget:ℝ) - Q - a + 66384675633717 + R := by
  obtain ⟨i,hi,_,_,hc,hd|he⟩ := h.stop₃ (raise_active ht)
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 2 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 2 by omega)
    have hp := hold i hi
    norm_num [M] at hp
    linarith only [hs, hZ, hR, hd', hp]
  · have hp := hfine _ _ i hi he hc
    unfold Two.offset at hp
    norm_num [M,budget,Q,q] at hp ⊢
    linarith only [hp]

theorem high_start (h : Further n J D C) (ha : Choice K s a)
    (he : ∀ c : ℤ, s < 2*(M:ℝ) + budget - c → C (K+2) c 0)
    (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hp : Z < (budget:ℝ) - Q - a + 66384675633717 + R) :
    High n J C (K+2) (a+period₂) := by
  have hl := ha.low
  have hb : s < 2*(M:ℝ)+budget-((a+period₂:ℤ):ℝ) := by
    norm_num [M,budget,Q,period₂] at hp ⊢
    linarith only [hZ,hR,hp]
  have hx : a+period₂ < thrice := by
    have hx' : ((a+period₂:ℤ):ℝ) < (thrice:ℝ) := by
      norm_num [M,budget,period₂,thrice] at hb ⊢
      linarith only [hs,hb]
    exact_mod_cast hx'
  refine ⟨align_up ha.aligned,0,Nat.zero_le _,?_,?_,he _ hb⟩
  · norm_num [Q,period₂,allowance] at hl ⊢
    omega
  · simpa only [h.zero,Nat.cast_zero,add_zero] using hx.le

theorem pay_upper (h : Further n J D C) (ha : Choice K s a)
    (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (ht : Active n J C (K-v+2) (Two.offset a k+period₂)) :
    Z < R := by
  obtain ⟨i,hi,_,_,hc,hd|he⟩ := h.stop₃ (raise_active ht)
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 1 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 1 by omega)
    have hp := hold i hi
    norm_num [M] at hp
    linarith only [hd',hp]
  · have hp := hfine _ _ i hi he hc
    have ht' := ha.paid
    norm_num [M,Two.offset,period₂,Q,budget] at hp ht'
    linarith only [hp,ht',hR,hZ]


theorem no_slots (h : Further n J D C) (h₀ : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (he' : ∀ a : ℤ, s < (M:ℝ)+budget-a → C (K+1) a 0)
    (he'' : ∀ a : ℤ, s < 2*(M:ℝ)+budget-a → C (K+2) a 0)
    (hk : J n + 1 = k) (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    {b d : ℕ} (hv : Slots k v b d) : False := by
  obtain ⟨a,ha⟩ := choose_offset K hs
  have hr := end_room hk ha
  have hr' : 4216 ≤ a-q+J n := by
    have he := hv.2
    unfold Two.offset at hr
    unfold q period₂ period₃ at *
    omega
  have hfirst := lift_entry (h.first h₀ he ha (by unfold q at hr'; omega))
  have hbase : Active n J C (K-v+1) (Two.offset a k + q) := by
    simpa only [add_zero] using h.translate (j := 0) (c := 0) (K := K) (a := a) hv
      (by simpa only [add_zero] using hfirst) (by unfold q; omega)
  have hp := first_cost h hs hZ hR hold hfine hbase
  have hhigh := high_start h ha he'' hs hZ hR hp
  have hdown := lift_entry (h.triple hhigh (by unfold period₂ period₃; unfold q at hr'; omega))
  have hmid : Active n J C (K-v) (Two.offset a k) := by
    have h₁ : Active n J C (K+(-1)) (a+(-q)) := by
      rw [show K+(-1)=K+2-3 by omega,show a+(-q) = a+period₂-period₃ by
        unfold q period₂ period₃
        omega]
      exact hdown
    have h₂ := h.translate hv h₁ (by omega)
    rw [show K-v+1+(-1)=K-v by omega,show Two.offset a k + q + (-q) = Two.offset a k by omega] at h₂
    exact h₂
  have hp' := baseline_cost h.toLonger hs hZ hR hold hfine hmid
  have hu := upper_start h.toLonger ha he' hs hZ hR hp'
  have ht : Active n J C (K-v+2) (Two.offset a k + period₂) := by
    have h₂ := h.translate hv hu (by unfold period q; omega)
    rw [show K-v+1+1=K-v+2 by omega,show Two.offset a k + q + period = Two.offset a k + period₂ by
       unfold q period period₂
       omega] at h₂
    exact h₂
  have hz := pay_upper h ha hZ hR hold hfine ht
  have hl := h.triple (raise_active ht) (by
    have hh := lower_room ha hk hZ hR hz
    unfold period period₂ at hh
    unfold period₂ period₃
    omega)
  obtain ⟨i,hi,_,_,hc,hd|hend⟩ := h.stop hl
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 2 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 2 by omega)
    have hprice := hold i hi
    norm_num [M] at hprice
    linarith only [hs,hZ,hR,hd',hprice]
  · have hprice := hfine _ _ i hi hend hc
    have hlow := ha.paid
    norm_num [M,budget,Two.offset,period₂,period₃,Q] at hprice hlow
    linarith only [hprice,hlow,hR,hZ]

#print axioms enter_high
#print axioms net₃
#print axioms fine_step₃
#print axioms further
#print axioms raise_active
#print axioms align_up
#print axioms align_three
#print axioms Further.stop₃
#print axioms Further.triple
#print axioms Further.triples
#print axioms Further.shift
#print axioms slots
#print axioms Further.translate
#print axioms first_cost
#print axioms high_start
#print axioms pay_upper
#print axioms no_slots
end
end Winding.History.OpenPath.Reset.Three

namespace Winding.History.OpenPath.ResetPrice.Triple
open Shift First FirstTilt Real SlopeOrigin Slope Reset Reset.Three
noncomputable section
variable {x t w n N u v k : ℕ}

theorem price_bound (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (h : Run x w n k v)
    (hk : k = 431166034846567*u + 483615324366283*v) :
    3*u ≤ v+1 := by
  have hf := fun i hi => h.big.trans (h.stays i hi)
  have hr := further scan rows hN h.unit hf
  have hs : s w = (M:ℝ)*(log ((w:ℝ)-3/2)/ell - B w) := rfl
  have h₀ : D w 0 = B w := by simp [D]
  have hc := Double.price_bound scan rows (by omega) h hk
  by_contra! hh
  obtain ⟨b,d,hslot⟩ := slots hk (by omega) (by omega)
  exact no_slots hr h₀ (fun _ => enter_empty h.unit hs) (fun _ => Reset.Two.enter_above h.unit hs)
    (fun _ => enter_high h.unit hs)
    h.total (nonnegative h) (preserved h) (ticks h.big) (old scan h) (fine h) hslot

theorem geometry (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    ∃ u v : ℕ, 1 ≤ u ∧ 3*u ≤ v+1 ∧
      oddCount x t = 431166034846567*u + 483615324366283*v ∧
      t = 683381996816440*u + 766512153894657*v := by
  have hx : 2^64 ≤ x := by
    by_contra! hb
    exact small x (by omega) t hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hf.2.1
  change Failure x (1+n) at hf
  obtain ⟨u,v,hu,hk,ht⟩ := cone scan rows (by omega) small hf
  have hr := from_start hx hf (reconstruct hk ht)
  exact ⟨u,v,hu,price_bound scan rows hN hr hk,hk,ht⟩

theorem determinant (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    1882012007945416 * (t:ℤ) - 2982918458500411 * oddCount x t ≤ 1 := by
  obtain ⟨u,v,_,hg,hk,ht⟩ := geometry scan rows hN small hf
  have he : 1882012007945416 * (t:ℤ) - 2982918458500411 * oddCount x t =
      3*(u:ℤ)-v := by
    rw [hk,ht]
    push_cast
    ring
  omega

theorem pair (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (small : Agreement (2^64-1))
    (hf : Failure x t) :
    (oddCount x t = 1398396683579133 ∧ t = 2216406304605754) ∨
    (1882012007945416 ≤ oddCount x t ∧ 2982918458500411 ≤ t) := by
  obtain ⟨u,v,hu,hg,hk,ht⟩ := geometry scan rows hN small hf
  by_cases h : v = 2
  · left
    omega
  right
  omega

theorem agreement (scan : FiniteWindow.FastMixed)
    (rows : Short.RowsWithin 4096 Eval.head.get local12 N)
    (hN : 1650000005500016 ≤ N) (small : Agreement (2^64-1))
    (hx : 1 < x) (ht : t < 2216406304605754) :
    CoefficientAt x t ↔ DropAt x t := by
  apply first_iff hx
  intro i hi hf
  rcases pair scan rows hN small hf with h|h <;> omega

#print axioms price_bound
#print axioms geometry
#print axioms determinant
#print axioms pair
#print axioms agreement
end
end Winding.History.OpenPath.ResetPrice.Triple

namespace Winding.SlopeProducts.Deadline.Tripled
open Shift History History.OpenPath History.OpenPath.First

variable {L J K : List Cert.Job} {x t : ℕ}

theorem first_descent (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Executed [] d)
    (small : Agreement (2^64-1)) (hx : 1 < x) (ht : t < 2216406304605754) :
    CoefficientAt x t ↔ DropAt x t := by
  obtain ⟨scan,rows⟩ := all4096 h97 hL heL hJ heJ hK heK
  exact ResetPrice.Triple.agreement scan rows (by decide) small hx ht

theorem first_obstruction (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Executed [] d)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    (1882012007945416 * (t:ℤ) - 2982918458500411 * oddCount x t ≤ 1) ∧
      ((oddCount x t = 1398396683579133 ∧ t = 2216406304605754) ∨
        (1882012007945416 ≤ oddCount x t ∧ 2982918458500411 ≤ t)) := by
  obtain ⟨scan,rows⟩ := all4096 h97 hL heL hJ heJ hK heK
  exact ⟨ResetPrice.Triple.determinant scan rows (by decide) small hf,
    ResetPrice.Triple.pair scan rows (by decide) small hf⟩

/-- One set of jobs pays both bounds. The convergence floor is used by the
cycle argument and the small agreement premise by the finite one. -/
theorem joint (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Executed [] d)
    (floor48 : SmallDescent 48) (small : Agreement (2^64-1)) :
    (∀ z n : ℕ, 0 < z → 0 < n → ordinary^[n] z = z → (z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) →
      ((Ordinary.oddVisits z n = 1882012007945416 ∧ n = 4864930466445827) ∨
        (2365627332311699 ≤ Ordinary.oddVisits z n ∧
          3749430612395068 ≤ n - Ordinary.oddVisits z n ∧ 6115057944706767 ≤ n))) ∧
    (∀ x t : ℕ, 1 < x → t < 2216406304605754 → (CoefficientAt x t ↔ DropAt x t)) := by
  obtain ⟨scan,rows⟩ := all4096 h97 hL heL hJ heJ hK heK
  refine ⟨?_,fun _ _ hx ht => ResetPrice.Triple.agreement scan rows (by decide) small hx ht⟩
  have hm := (FiniteWindow.mixed_iff _ _ _).mp
    (mixed_by (weaken (closed2048 h97) (by decide : 2048 ≤ 100000)))
  have hr := (Slope.Short.rows_iff _ _ _).mp (rows.weaken (by decide) le_rfl)
  have h := Slope.Bounded.certified floor48 hm hr
  intro z n hz hn hc hne
  have hp := Slope.Bounded.DoubleRate.ordinary_pair (j := 3) h
    (by decide) (by decide) (by decide) hz hn hc hne
  norm_num [Slope.Bounded.DoubleRate.den,Slope.Bounded.DoubleRate.num,P,Q,
    Slope.Bounded.q0,Slope.Bounded.p0] at hp
  omega

#print axioms joint
#print axioms first_descent
#print axioms first_obstruction
end Winding.SlopeProducts.Deadline.Tripled
