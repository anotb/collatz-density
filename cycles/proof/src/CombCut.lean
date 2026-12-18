import CombPhase

/-!
# Last crossing and the finite arithmetic test

All conditions of Covered use only integers and finite ranges. A cut can be
chosen separately for each starting time and depth. The odd count in a
partial right word gives the date of the next pending odd input.
-/
namespace Winding.Comb
open History History.OpenPath Shift Translate Finset Real

def Crossing (B t d : ℕ) : Prop :=
  t < stop B ∧ t/32 ≤ d ∧ d < B-49 ∧ 0 < (t+1)/32 ∧
    c t + d + 1 < c (t+1) + (t+1)/32

def Clear (B z : ℕ) : Prop :=
  ∃ s < 100000, shortcut^[s] z < 2^48 ∨
    (shortcut^[s] z % 2 = 1 ∧ 2^B < 3*shortcut^[s] z + 1)

/-- An exact history behind the crossing, permitting the backward trit masks. -/
def Prior (B : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, z => ∃ y ≤ 2^B, ∃ a ≤ B, y%2 = 1 ∧ y%3 ≠ 0 ∧
      3*y+1 ≤ 2^B ∧ 2^a*z = 3*y+1 ∧ Prior B n y

/-- On the left, list all allowed positive gaps. Specifying the integer
sources includes the unit restriction on the original source. -/
def Left (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, d, w, h, z => d = h ∧ w = z
  | m+1, t, d, w, h, z =>
    ∃ v ≤ 2^B, ∃ g ≤ B, ∃ f < (t+1)/32,
      v%2 = 1 ∧ 0 < g ∧ 2^g*v = 3*w+1 ∧ c t+d+g = c (t+1)+f ∧
      Left B m (t+1) f v h z

/-- At an even shortcut only the strict upper test is necessary. -/
def Right (u h z L : ℕ) : Prop :=
  ∀ s ≤ L,
    let r := oddCount z s
    (0 < r → c u + h + s < c (u+r) + (u+r)/32) ∧
    (shortcut^[s] z % 2 = 1 → c (u+r) ≤ c u + h + s)

/-- The scanner can use any right length through 50 followed by 192
extra shortcuts. A direct tail may use fewer, including none. -/
def Covered (B : ℕ) : Prop :=
  ∀ t d, Crossing B t d → ∃ m ≤ 36, t+m ≤ stop B ∧
    ∀ h < B-49, ∀ y ≤ 2^B, ∀ w ≤ 2^B,
      w%2 = 1 → w%3 ≠ 0 → Interval B t d w → Prior B 14 w →
      Left B m t d w h (2*y+1) → Interval B (t+m) h (2*y+1) →
      Right (t+m) h (2*y+1) (min 242 (stop B-(t+m))) →
      Clear B (2*y+1)

variable {B i j t d g z w f h : ℕ} {x a D : ℕ → ℕ}

theorem positive_gap (ho : w%2 = 1) (ho' : z%2 = 1) (hstep : 2^g*z = 3*w+1) :
    0 < g := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hstep
  omega

theorem gap_bounds (ho : w%2 = 1) (ho' : z%2 = 1) (hstep : 2^g*z = 3*w+1)
    (hc : 3*w+1 ≤ 2^B) : 0 < g ∧ g ≤ B := by
  constructor
  · exact positive_gap ho ho' hstep
  · have ht : 2^g ≤ (2 : ℕ)^B := (Nat.le_mul_of_pos_right _ (show 0 < z by omega)).trans
      (hstep.le.trans hc)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

theorem Level.gap (h₀ : Level B i w d) (h₁ : Level B (i+1) z f)
    (hp : 0 < w) (hp' : 0 < z) (ha : 2^g*z = 3*w+1) :
    c i+d+g = c (i+1)+f := by
  obtain ⟨u,hul,huh,hu⟩ := h₀
  obtain ⟨v,hvl,hvh,hv⟩ := h₁
  have hw : (0 : ℝ) < w := by exact_mod_cast hp
  have hz : (0 : ℝ) < z := by exact_mod_cast hp'
  have hs : (2 : ℝ)^g*z = 3*w+1 := by exact_mod_cast ha
  have hl : log 3 + log w ≤ g*log 2 + log z := by
    rw [← log_mul (by norm_num) hw.ne',← log_pow,← log_mul (by positivity) hz.ne',hs]
    exact log_le_log (by positivity) (by linarith)
  have hh : g*log 2 + log z ≤ log 3 + log w + 1/3 := by
    have hc := log_le_sub_one_of_pos (show 0 < (3*(w:ℝ)+1)/(3*w) by positivity)
    rw [log_div (by positivity) (by positivity),← hs,log_mul (by positivity) hz.ne',
      log_pow,log_mul (by norm_num) hw.ne',hs] at hc
    have hd : (3*(w:ℝ)+1)/(3*w) ≤ 4/3 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [show (1:ℝ) ≤ w by exact_mod_cast hp])
    linarith only [hc,hd]
  have hu₀ : 0 < u := lt_trans (by norm_num [den,Q]) hul
  have hu₁ : u < 1/10 := huh.trans (by norm_num [den,Q])
  have hv₀ : 0 < v := lt_trans (by norm_num [den,Q]) hvl
  have hv₁ : v < 1/10 := hvh.trans (by norm_num [den,Q])
  rw [Nat.cast_add,Nat.cast_one] at hv
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rcases lt_trichotomy (c i+d+g) (c (i+1)+f) with h | h | h
  · have ht : (c i : ℝ)+d+g+1 ≤ (c (i+1) : ℝ)+f := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hu,hv,hl,hv₁,hu₀,mul_le_mul_of_nonneg_right ht h2.le,log_intervals.1]
  · exact h
  · have ht : (c (i+1) : ℝ)+f+1 ≤ (c i : ℝ)+d+g := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hu,hv,hh,hu₁,hv₀,mul_le_mul_of_nonneg_right ht h2.le,log_intervals.1]

structure Strip (B : ℕ) (x a D : ℕ → ℕ) : Prop where
  ray : Ray x a
  cap : ∀ i ≤ stop B, 3*x i+1 ≤ 2^B
  depth : ∀ i ≤ stop B, D i < B-49
  box : ∀ i ≤ stop B, Interval B i (D i) (x i)
  gap : ∀ i < stop B, c i+D i+a i = c (i+1)+D (i+1)

theorem strip_of_run (r : Ray x a) (hs : SmallDescent 48) (hB : B ≤ 109)
    (hc : ∀ i ≤ stop B, 3*x i+1 ≤ 2^B) (hr : Run x 0 (stop B) 2 1.000001) :
    ∃ D : ℕ → ℕ, Strip B x a D := by
  have hh (i : ℕ) : ∃ h, i ≤ stop B → h < B-49 ∧ Level B i (x i) h := by
    by_cases hi : i ≤ stop B
    · obtain ⟨m,ξ,hξ,hξ',he⟩ := hr i hi
      rw [zero_add] at he
      obtain ⟨h,h₁,h₂⟩ := level_of_phase (by unfold stop at hi; omega : i ≤ 1920)
        (r.floor48 hs i) (hc i hi) hξ hξ' he
      exact ⟨h,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose D hD using hh
  have hp (i : ℕ) : 0 < x i := by have := r.odd i; omega
  exact ⟨D,r,hc,fun i hi => (hD i hi).1,fun i hi => (hD i hi).2.interval (hp i),
    fun i hi => (hD i hi.le).2.gap (hD (i+1) hi).2 (hp i) (hp _) (r.step i)⟩

theorem Strip.crossing (v : Strip B x a D) :
    ∃ t, Crossing B t (D t) ∧ ∀ i, t < i → i ≤ stop B → D i < i/32 := by
  let dates := (range (stop B+1)).filter (fun i => i/32 ≤ D i)
  have hne : dates.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.zero_le _⟩⟩
  let t := dates.max' hne
  obtain ⟨ht,hd⟩ := mem_filter.mp (max'_mem dates hne)
  have htle : t ≤ stop B := Nat.le_of_lt_succ (mem_range.mp ht)
  have hh : t < stop B := by
    have ha : t/32 ≤ D t := hd
    have hb := v.depth t htle
    unfold stop at *
    omega
  have hlast (i : ℕ) (hi : t < i) (hi' : i ≤ stop B) : D i < i/32 := by
    by_contra! h
    exact hi.not_ge (le_max' dates i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  have ha := (gap_bounds (v.ray.odd t) (v.ray.odd (t+1)) (v.ray.step t) (v.cap t htle)).1
  have hb := hlast (t+1) (by omega) hh
  have hg := v.gap t hh
  exact ⟨t,⟨hh,hd,v.depth t htle,by omega,by omega⟩,hlast⟩

theorem Strip.prior (v : Strip B x a D) (t n : ℕ) (ht : t ≤ stop B) (hn : n ≤ t) :
    Prior B n (x t) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hp := v.cap t (by omega)
      have hg := gap_bounds (v.ray.odd t) (v.ray.odd (t+1)) (v.ray.step t) hp
      exact ⟨x t,by omega,a t,hg.2,v.ray.odd t,(v.ray.at_date t).1,hp,
        v.ray.step t,ih t (by omega) (by omega)⟩

theorem Strip.left (v : Strip B x a D) (t m : ℕ) (ht : t+m ≤ stop B)
    (hlast : ∀ i, t < i → i ≤ stop B → D i < i/32) :
    Left B m t (D t) (x t) (D (t+m)) (x (t+m)) := by
  induction m generalizing t with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    have hh : t+1 ≤ stop B := by omega
    have hp := v.cap (t+1) hh
    have hg := gap_bounds (v.ray.odd t) (v.ray.odd (t+1)) (v.ray.step t) (v.cap t (by omega))
    refine ⟨x (t+1),by omega,a t,hg.2,D (t+1),hlast (t+1) (by omega) hh,
      v.ray.odd _,hg.1,v.ray.step t,v.gap t hh,?_⟩
    rw [show t+(m+1) = t+1+m by omega]
    exact ih (t+1) (by omega) (fun i hi hi' => hlast i (by omega) hi')

theorem pending (r : Ray x a) (s : ℕ) :
    ∃ p : ℕ, s+p = clock (oddCount (x 0) s) a ∧
      shortcut^[s] (x 0) = 2^p * x (oddCount (x 0) s) := by
  induction s with
  | zero => exact ⟨0,by simp [clock],by simp⟩
  | succ s ih =>
    obtain ⟨p,hp,he⟩ := ih
    let i := oddCount (x 0) s
    have hs : 2^a i*x (i+1) = 3*x i+1 := r.step i
    rw [oddCount_succ,Function.iterate_succ_apply',he]
    cases p with
    | zero =>
      rw [pow_zero,one_mul,r.odd]
      have ht : clock (i+1) a = clock i a + a i := sum_range_succ a i
      have hg := positive_gap (r.odd i) (r.odd (i+1)) hs
      refine ⟨a i-1,?_,?_⟩
      · change s+1+(a i-1) = clock (i+1) a
        change s+0 = clock i a at hp
        omega
      · change shortcut (x i) = 2^(a i-1) * x (i+1)
        rw [shortcut,r.odd,ite_eq_right (by decide),← hs]
        rw [show a i = (a i-1)+1 by omega,pow_succ',mul_assoc]
        rw [Nat.sub_add_cancel hg]
        omega
    | succ p =>
      rw [pow_succ',mul_assoc,show 2*(2^p*x (oddCount (x 0) s))%2 = 0 by omega,add_zero]
      exact ⟨p,by omega,by rw [shortcut,ite_eq_left (by omega)]; omega⟩

theorem odd_position (r : Ray x a) (s : ℕ) (ho : shortcut^[s] (x 0)%2 = 1) :
    s = clock (oddCount (x 0) s) a ∧ shortcut^[s] (x 0) = x (oddCount (x 0) s) := by
  obtain ⟨p,hp,he⟩ := pending r s
  cases p with
  | zero => exact ⟨hp,by simpa only [pow_zero,one_mul] using he⟩
  | succ p => rw [he,pow_succ',mul_assoc] at ho; omega

theorem Strip.accum (v : Strip B x a D) (u r : ℕ) (hr : u+r ≤ stop B) :
    c u + D u + clock r (fun i => a (u+i)) = c (u+r) + D (u+r) := by
  induction r with
  | zero => simp [clock]
  | succ r ih =>
    have he : clock (r+1) (fun i => a (u+i)) = clock r (fun i => a (u+i)) + a (u+r) :=
      sum_range_succ (fun i => a (u+i)) r
    rw [he,← add_assoc,ih (by omega),← Nat.add_assoc u r]
    exact v.gap (u+r) hr

theorem Strip.right (v : Strip B x a D) (u L : ℕ) (hu : u+L ≤ stop B)
    (hlast : ∀ i, u < i → i ≤ stop B → D i < i/32) : Right u (D u) (x u) L := by
  intro s hs
  let r := oddCount (x u) s
  have hr : u+r ≤ stop B := by have : r ≤ s := odd_bound _ _; omega
  have he := v.accum u r hr
  have hw := v.ray.tail u
  obtain ⟨p,hp,_⟩ := pending hw s
  change s+p = clock r (fun i => a (u+i)) at hp
  change (0 < r → c u + D u + s < c (u+r) + (u+r)/32) ∧
    (shortcut^[s] (x u)%2 = 1 → c (u+r) ≤ c u+D u+s)
  constructor
  · intro h
    have := hlast (u+r) (by omega) hr
    omega
  · intro h
    have ht : s = clock r (fun i => a (u+i)) := (odd_position hw s h).1
    omega

theorem Strip.clear (v : Strip B x a D) (hc : Covered B) :
    ∃ u ≤ stop B, Clear B (x u) := by
  obtain ⟨t,ht,hlast⟩ := v.crossing
  obtain ⟨m,_,hm,hcut⟩ := hc t _ ht
  have ht' := ht.1.le
  have hprev : 14 ≤ t := by have := ht.2.2.2.1; omega
  have hp := v.cap t ht'
  have hq := v.cap (t+m) hm
  have hy : 2*(x (t+m)/2)+1 = x (t+m) := by have := v.ray.odd (t+m); omega
  have H := hcut _ (v.depth (t+m) hm) (x (t+m)/2) (by omega) (x t) (by omega)
    (v.ray.odd t) (v.ray.at_date t).1 (v.box t ht') (v.prior t 14 ht' hprev)
  rw [hy] at H
  exact ⟨t+m,hm,H (v.left t m hm hlast) (v.box _ hm)
    (v.right (t+m) _ (by omega) (fun i hi hi' => hlast _ (by omega) hi'))⟩

#print axioms Level.gap
#print axioms strip_of_run
#print axioms Strip.crossing
#print axioms pending
#print axioms Strip.clear
end Winding.Comb
