import DoubleReset

/-!
Three parallel comparisons. The central one fixes the phase of the
starting value, the upper one buys two drops, and the lower one
would have to finish below its starting value.
-/
namespace Winding.History.OpenPath.Reset.Two
open Slope SlopeOrigin Shift Real
noncomputable section

variable {n k v N w i : ℕ} {K L a : ℤ}
  {J : ℕ → ℕ} {D : ℕ → ℤ} {C : ℤ → ℤ → ℕ → Prop} {s Z R : ℝ}

theorem baseline_cost (h : Longer n J D C)
    (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (ht : Active n J C (K-v) (offset a k)) :
    Z < (budget:ℝ) - Q - a + R := by
  obtain ⟨i,hi,_,_,hc,hd|he⟩ := h.stop₂ ht
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 2 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 2 by omega)
    have hp := hold i hi
    norm_num [M] at hp
    linarith only [hs, hZ, hR, hd', hp]
  · have hp := hfine _ _ i hi he hc
    unfold offset at hp
    norm_num [M,budget,Q] at hp ⊢
    linarith only [hp]

theorem upper_start (h : Longer n J D C) (ha : Choice K s a)
    (he : ∀ c : ℤ, s < (M:ℝ) + budget - c → C (K+1) c 0)
    (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hp : Z < (budget:ℝ) - Q - a + R) :
    Active n J C (K+1) (a+period) := by
  have hl := ha.low
  have hb : s < (M:ℝ)+budget-((a+period:ℤ):ℝ) := by
    norm_num [M,budget,Q,period] at hp ⊢
    linarith only [hZ,hR,hp]
  have hx : a+period < twice := by
    have hx' : ((a+period:ℤ):ℝ) < (twice:ℝ) := by
      norm_num [M,budget,period,twice] at hb ⊢
      linarith only [hs,hb]
    exact_mod_cast hx'
  refine ⟨align_above ha.aligned,0,Nat.zero_le _,?_,?_,he _ hb⟩
  · norm_num [Q,period,allowance] at hl ⊢
    omega
  · simpa only [h.zero,Nat.cast_zero,add_zero] using hx.le

theorem upper_cost (h : Longer n J D C) (ha : Choice K s a)
    (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    (ht : Active n J C (K-v+1) (offset a k+period)) :
    Z < R := by
  obtain ⟨i,hi,_,_,hc,hd|he⟩ := h.stop₂ ht
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 1 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 1 by omega)
    have hp := hold i hi
    norm_num [M] at hp
    linarith only [hd',hp]
  · have hp := hfine _ _ i hi he hc
    have ht' := ha.paid
    norm_num [M,offset,period,Q,budget] at hp ht'
    linarith only [hp,ht',hR,hZ]

theorem lower_room (ha : Choice K s a) (hk : J n+1=k)
    (hZ : s ≤ Z) (hR : R < 56650000000000) (hz : Z < R) :
    4216 ≤ offset a k + period - period₂ + J n := by
  have hp := ha.paid
  norm_num [budget,Q] at hp
  have ha' : 62183970653433 < (a:ℝ) := by linarith only [hp,hZ,hR,hz]
  have hb : 62183970653433 < a := by exact_mod_cast ha'
  unfold offset period period₂ Q
  omega

theorem no_slots (h : Longer n J D C) (h₀ : D 0 = K)
    (he : ∀ a : ℤ, s < (budget:ℝ)-a → C K a 0)
    (he' : ∀ a : ℤ, s < (M:ℝ)+budget-a → C (K+1) a 0)
    (hk : J n + 1 = k) (hs : 0 ≤ s) (hZ : s ≤ Z) (hR : R < 56650000000000)
    (hold : OldEnd n D K v Z R) (hfine : FineEnd n C K k v Z R)
    {b d : ℕ} (hv : Slots k v b d) : False := by
  obtain ⟨a,ha⟩ := choose_offset K hs
  have hbase := h.baseline h₀ he hv ha hk
  have hp := baseline_cost h hs hZ hR hold hfine hbase
  have ht := h.above h₀ he hv ha hk (upper_start h ha he' hs hZ hR hp)
  have hz := upper_cost h ha hZ hR hold hfine ht
  have hl := h.double ht (lower_room ha hk hZ hR hz)
  obtain ⟨i,hi,_,_,hc,hd|hend⟩ := h.stop hl
  · have hd' : (D i:ℝ) ≤ K - (v:ℝ) - 2 :=
      by exact_mod_cast (show D i ≤ K - (v:ℤ) - 2 by omega)
    have hprice := hold i hi
    norm_num [M] at hprice
    linarith only [hs,hZ,hR,hd',hprice]
  · have hprice := hfine _ _ i hi hend hc
    have hlow := ha.paid
    norm_num [M,budget,offset,period,period₂,Q] at hprice hlow
    linarith only [hprice,hlow,hR,hZ]

#print axioms baseline_cost
#print axioms upper_start
#print axioms upper_cost
#print axioms lower_room
#print axioms no_slots
end
end Winding.History.OpenPath.Reset.Two
