import LatePhase

/-!
# A latest exact crossing witness

Only after rejoining do we use an interval, a floor, or a peak bound.
The alternative prefix has positive odd states and a formal depth.
-/
namespace Winding.CombLate
open History History.OpenPath Shift Comb Finset

structure State where
  x : ℕ
  d : ℕ

def State.valid (z : State) : Prop := z.x%2 = 1 ∧ z.x%3 ≠ 0

def realPath (x D : ℕ → ℕ) (i : ℕ) : State := ⟨x i,D i⟩

def Edge (i : ℕ) (p q : State) : Prop :=
  ∃ g : ℕ, 0 < g ∧ 2^g*q.x = 3*p.x+1 ∧ c i+p.d+g = c (i+1)+q.d

structure Chain (z : ℕ → State) (s v : ℕ) : Prop where
  valid : ∀ i, s ≤ i → i ≤ v → (z i).valid
  below : ∀ i, s < i → i ≤ v → (z i).d < i/32
  edge : ∀ i, s ≤ i → i < v → Edge i (z i) (z (i+1))

def Target (s d : ℕ) : Prop := s/32 ≤ d ∧ 6 ≤ d ∧ d ≤ 23

/-- An exact path with an admissible unmasked start. -/
def Reaches (t v : ℕ) (q : State) : Prop :=
  ∃ w : ℕ → State, Target t (w t).d ∧ Chain w t v ∧ w v = q

structure Witness (x D : ℕ → ℕ) (s₀ s : ℕ) (z : ℕ → State) : Prop where
  first : s₀ ≤ s
  stop : s < T
  crossing : s/32 ≤ (z s).d
  chain : Chain z s T
  original : s = s₀ → ∀ i, s ≤ i → i ≤ T → z i = realPath x D i
  changed : s₀ < s → Target s (z s).d
  agrees : ∀ i, s+7 ≤ i → i ≤ T → z i = realPath x D i

def Unpruned (s : ℕ) (z : ℕ → State) : Prop :=
  ∀ t v, s < t → t < v → v ≤ t+7 → v ≤ T → ¬Reaches t v (z v)

variable {x a D : ℕ → ℕ} {s₀ s t u v m n : ℕ} {z w : ℕ → State}

theorem Original.crossing (r : Original x a D) :
    ∃ s, Witness x D s s (realPath x D) := by
  let dates := (range (T+1)).filter (fun i => i/32 ≤ D i)
  have hne : dates.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.zero_le _⟩⟩
  let s := dates.max' hne
  obtain ⟨ht,hd⟩ := mem_filter.mp (max'_mem dates hne)
  have htl : s ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
  have hh : s < T := by
    have ha : s/32 ≤ D s := hd
    have hb := r.strict s htl
    unfold T at *
    omega
  refine ⟨s,le_rfl,hh,hd,⟨?_,?_,?_⟩,fun _ _ _ _ => rfl,fun h => (lt_irrefl _ h).elim,
    fun _ _ _ => rfl⟩
  · exact fun i _ hi => ⟨r.odd i hi,r.unit i hi⟩
  · intro i hi hu
    change D i < i/32
    by_contra! h
    exact hi.not_ge (le_max' dates i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  · exact fun i _ hi => ⟨a i,(r.step i hi).1,(r.step i hi).2,r.gap i hi⟩

def splice (w z : ℕ → State) (v i : ℕ) : State := if i < v then w i else z i

theorem Chain.splice (h : Chain z s T) (ht : s < t)
    (hw : Chain w t v) (he : w v = z v) : Chain (CombLate.splice w z v) t T := by
  constructor
  · intro i hi hi'
    rw [CombLate.splice]
    split
    · exact hw.valid _ hi (by omega)
    · exact h.valid _ (by omega) hi'
  · intro i hi hi'
    rw [CombLate.splice]
    split
    · exact hw.below _ hi (by omega)
    · exact h.below _ (by omega) hi'
  · intro i hi hi'
    by_cases hx : i < v
    · have hh : CombLate.splice w z v (i+1) = w (i+1) := by
        rw [CombLate.splice]
        split
        · rfl
        · rw [show i+1=v by omega,he]
      rw [hh,CombLate.splice,ite_eq_left hx]
      exact hw.edge _ hi hx
    · rw [CombLate.splice,CombLate.splice,ite_eq_right hx,ite_eq_right (by omega)]
      exact h.edge _ (by omega) hi'

/-- Replacing a prefix of a replacement is legitimate. The new splice
agrees with the real path by t+7 even if v precedes the old rejoin. -/
theorem Witness.replace (h : Witness x D s₀ s z)
    (ht : s < t) (htv : t < v) (hj : v ≤ t+7) (hv : v ≤ T) (ha : Reaches t v (z v)) :
    ∃ p, Witness x D s₀ t p := by
  obtain ⟨w,hw,hchain,he⟩ := ha
  have hs := h.first
  have he' : splice w z v t = w t := by rw [splice,ite_eq_left htv]
  refine ⟨splice w z v,by omega,by omega,by rw [he']; exact hw.1,
    h.chain.splice ht hchain he,fun e => (by omega),fun _ => by rw [he']; exact hw,?_⟩
  intro i hi hi'
  rw [splice,ite_eq_right (by omega)]
  exact h.agrees i (by omega) hi'

theorem latest (r : Original x a D) :
    ∃ s₀ s z, Witness x D s₀ s z ∧ Unpruned s z := by
  classical
  obtain ⟨s₀,h₀⟩ := r.crossing
  let dates := (range T).filter (fun i => ∃ z, Witness x D s₀ i z)
  have hne : dates.Nonempty :=
    ⟨s₀,mem_filter.mpr ⟨mem_range.mpr h₀.stop,_,h₀⟩⟩
  let s := dates.max' hne
  obtain ⟨_,z,hz⟩ := mem_filter.mp (max'_mem dates hne)
  refine ⟨s₀,s,z,hz,?_⟩
  intro t v hst htv hj hv hr
  obtain ⟨w,hw⟩ := hz.replace hst htv hj hv hr
  exact hst.not_ge (le_max' dates t (mem_filter.mpr ⟨mem_range.mpr hw.stop,_,hw⟩))

theorem Witness.row (h : Witness x D s₀ s z) (r : Original x a D) :
    Crossing 112 s (z s).d := by
  have hs := h.stop
  have hd : (z s).d < 63 := by
    rcases h.first.eq_or_lt with e|e
    · rw [h.original e.symm _ le_rfl hs.le]
      exact r.strict s hs.le
    · exact (h.changed e).2.2.trans_lt (by decide)
  obtain ⟨a,ha,_,he⟩ := h.chain.edge s le_rfl hs
  have hb := h.chain.below (s+1) (by omega) hs
  exact ⟨hs,h.crossing,hd,by omega,by omega⟩

theorem Witness.actual (h : Witness x D s₀ s z)
    (hm : 6 ≤ (z s).d → (z s).d ≤ 23 → 7 ≤ m)
    {i : ℕ} (hi : s+m ≤ i) (hi' : i ≤ T) : z i = realPath x D i := by
  rcases h.first.eq_or_lt with e|e
  · exact h.original e.symm i (by omega) hi'
  · have hh := (h.changed e).2
    exact h.agrees i (by have := hm hh.1 hh.2; omega) hi'

theorem Original.prior (r : Original x a D) (hs : s ≤ T) (hn : n ≤ s) :
    Prior 112 n (x s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      have hp := r.cap s (by omega)
      have hh := (r.step s hs).2
      have hg := gap_bounds (r.odd s (by omega)) (r.odd (s+1) hs) hh hp
      exact ⟨x s,by omega,a s,hg.2,r.odd s (by omega),r.unit s (by omega),hp,hh,
        ih (by omega) (by omega)⟩

/-- The original source retains the prior history and its own interval.
Every replacement that might lack these facts is unmasked. -/
theorem Witness.source (h : Witness x D s₀ s z) (r : Original x a D) :
    (z s).valid ∧ (Target s (z s).d ∨
      (Prior 112 14 (z s).x ∧ JBox 112 s (z s).d (z s).x)) := by
  refine ⟨h.chain.valid s le_rfl h.stop.le,?_⟩
  rcases h.first.eq_or_lt with e|e
  · right
    have ht : 0 < (s+1)/32 := (h.row r).2.2.2.1
    rw [h.original e.symm _ le_rfl h.stop.le]
    exact ⟨r.prior h.stop.le (by omega),r.box _ h.stop.le⟩
  · exact Or.inl (h.changed e)

/-- Convert the admissible left prefix to exactly the gap-word and affine
constraint, including a replacement without a ceiling on its source. -/
theorem Chain.affine (h : Chain z s T) (hm : s+m ≤ T) :
    ∃ A C : ℕ, Word m s (z s).d (z (s+m)).d A C ∧
      c s+(z s).d+A = c (s+m)+(z (s+m)).d ∧
      2^A*(z (s+m)).x = 3^m*(z s).x+C := by
  induction m generalizing s with
  | zero => exact ⟨0,0,⟨rfl,rfl,rfl⟩,by simp,by simp⟩
  | succ m ih =>
    have hs : s+1 ≤ T := by omega
    have ht : Chain z (s+1) T :=
      ⟨fun i hi hi' => h.valid i (by omega) hi',fun i hi hi' => h.below i (by omega) hi',
       fun i hi hi' => h.edge i (by omega) hi'⟩
    obtain ⟨g,hg,hg',he⟩ := h.edge s le_rfl hs
    obtain ⟨A,C,hword,ha,hv⟩ := ih ht (by omega)
    rw [show s+(m+1)=s+1+m by omega]
    refine ⟨g+A,3^m+2^g*C,?_,by omega,?_⟩
    · refine ⟨g,by omega,(z (s+1)).d,h.below _ (by omega) hs,C,?_,hg,he,rfl,?_⟩
      · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^g)).trans (Nat.le_add_left _ _)
      · rwa [Nat.add_sub_cancel_left]
    · rw [pow_add,mul_assoc,hv,pow_succ]
      calc
        _ = 3^m*(2^g*(z (s+1)).x)+2^g*C := by ring
        _ = _ := by rw [hg']; ring

#print axioms Original.crossing
#print axioms Witness.replace
#print axioms latest
#print axioms Witness.row
#print axioms Witness.actual
#print axioms Witness.source
#print axioms Chain.affine
end Winding.CombLate
