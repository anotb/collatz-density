import OpenVisit

/-!
# One integer lower bound for an entire suffix

For each earlier odd date s, the transported best incoming score at s
bounds the real coordinate at every later date from above, with a cost
of just over one unit. Taking the minimum to date makes the integer
bound nonincreasing while retaining the same one-sided error.
-/
namespace Winding.Translate
open History History.OpenPath Real Finset
noncomputable section

structure Ray (x a : ℕ → ℕ) : Prop where
  odd : ∀ i, x i % 2 = 1
  step : ∀ i, 2^a i * x (i+1) = 3*x i + 1
  unit : x 0 % 3 ≠ 0
  missing : Nonsettling (x 0)

def phase (x : ℕ) : ℝ := log x / ell

def raw (x a : ℕ → ℕ) (i : ℕ) : ℝ :=
  phase (x i) + (Q : ℝ) * clock i a - (P : ℝ) * i

def transported (x a : ℕ → ℕ) (i : ℕ) : ℤ :=
  B (x i) + (Q : ℤ) * clock i a - P * i

def record (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => u 0
  | i+1 => min (record u i) (u (i+1))

def K (x a : ℕ → ℕ) : ℕ → ℤ := record (transported x a)
def epsilon : ℝ := eta / ell

theorem record_dec (u : ℕ → ℤ) (i : ℕ) : record u (i+1) ≤ record u i :=
  min_le_left _ _

theorem record_attained (u : ℕ → ℤ) (i : ℕ) :
    ∃ s ≤ i, record u i = u s := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨s,hs,he⟩ := ih
    rw [record]
    rcases le_total (record u i) (u (i+1)) with h | h
    · exact ⟨s,by omega,(min_eq_left h).trans he⟩
    · exact ⟨i+1,le_rfl,min_eq_right h⟩

theorem record_le (u : ℕ → ℤ) (i : ℕ) : record u i ≤ u i := by
  cases i with
  | zero => exact le_rfl
  | succ _ => exact min_le_right _ _

variable {x a : ℕ → ℕ}

theorem Ray.at_clock (h : Ray x a) (i : ℕ) :
    shortcut^[clock i a] (x 0) = x i ∧ Shift.oddCount (x 0) (clock i a) = i := by
  obtain ⟨he,hc,_⟩ := odd_traversal h.odd h.step i
  exact ⟨he,hc⟩

theorem Ray.at_date (h : Ray x a) (i : ℕ) :
    x i % 3 ≠ 0 ∧ Nonsettling (x i) := by
  rw [← (h.at_clock i).1]
  exact ⟨unit_forward h.unit _,nonsettling_forward h.missing _⟩

theorem Ray.tail (h : Ray x a) (s : ℕ) :
    Ray (fun i => x (s+i)) (fun i => a (s+i)) :=
  ⟨fun i => h.odd (s+i),fun i => h.step (s+i),(h.at_date s).1,(h.at_date s).2⟩

theorem Ray.floor48 (h : Ray x a) (hs : SmallDescent 48) (i : ℕ) : 2^48 ≤ x i :=
  stays_high hs (h.at_date i).1 (h.at_date i).2 0

theorem Ray.pos (h : Ray x a) (i : ℕ) : 0 < (x i : ℝ) := by
  exact_mod_cast (show 0 < x i by have := h.odd i; omega)

private theorem time_mono (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    clock i a ≤ clock j a :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem raw_cost (h : Ray x a) (i : ℕ) :
    ell * raw x a i = log (x 0) + C (x 0) (clock i a) := by
  have hp : 0 < x 0 := by have := h.odd 0; omega
  obtain ⟨he,hc⟩ := h.at_clock i
  rw [cost_log hp,he,hc,raw,phase,mul_sub,mul_add,mul_div_cancel₀ _ ell_pos.ne']
  ring

theorem raw_change (h : Ray x a) {i j : ℕ} (hij : i ≤ j) :
    ell * (raw x a j - raw x a i) = C (x i) (clock j a - clock i a) := by
  have he := cost_add (x 0) (clock i a) (clock j a - clock i a)
  rw [Nat.add_sub_of_le (time_mono a hij),(h.at_clock i).1] at he
  rw [mul_sub,raw_cost h j,raw_cost h i,he]
  ring

theorem raw_loss (h : Ray x a) (n : ℕ) :
    raw x a 0 ≤ raw x a n + n * epsilon := by
  have hg : 0 ≤ ∑ i ∈ range (clock n a), g (shortcut^[i] (x 0)) :=
    sum_nonneg (fun _ _ => g_nonneg _)
  have he := raw_cost h n
  rw [C,(h.at_clock n).2] at he
  apply le_of_mul_le_mul_left _ ell_pos
  rw [mul_add,epsilon,mul_left_comm ell (n : ℝ),mul_div_cancel₀ _ ell_pos.ne']
  have h0 : ell * raw x a 0 = log (x 0) := by
    simp [raw,phase,clock,mul_div_cancel₀ _ ell_pos.ne']
  linarith only [he,h0,hg]

theorem raw_lower (h : Ray x a) (hs : SmallDescent 48) (i : ℕ) :
    (K x a i : ℝ) ≤ raw x a i := by
  have hx := h.floor48 hs i
  have ha := potential_upper (h.at_date i).1 hx
  unfold potential at ha
  have hb : (B (x i) : ℝ) ≤ phase (x i) := by
    rw [phase,le_div_iff₀ ell_pos]
    linarith only [ha,log_saving hx]
  have hk : (K x a i : ℝ) ≤ transported x a i := by
    exact_mod_cast record_le (transported x a) i
  apply hk.trans
  unfold transported raw
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact sub_le_sub (add_le_add hb le_rfl) le_rfl

/-- The bound uses the integer at the earlier date, including its rounding.
Replacing it by the real coordinate would lose the translated interval. -/
theorem upper_from (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    {i j : ℕ} (hij : i ≤ j) :
    raw x a j < (transported x a i : ℝ) + 1 + 600119 * epsilon := by
  obtain ⟨hu,hn⟩ := h.at_date i
  have hb := any_prefix hs Eval.head_valid hm hu hn (clock j a - clock i a)
  rw [← raw_change h hij,potential] at hb
  have hj : ell * raw x a i =
      log (x i) + ell * ((Q : ℝ) * clock i a - (P : ℝ) * i) := by
    rw [raw,phase,mul_sub,mul_add,mul_div_cancel₀ _ ell_pos.ne']
    ring
  apply lt_of_mul_lt_mul_left _ ell_pos.le
  rw [mul_add,epsilon,mul_left_comm ell 600119,mul_div_cancel₀ _ ell_pos.ne']
  unfold transported
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [hb,hj]

theorem raw_upper (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (i : ℕ) : raw x a i < (K x a i : ℝ) + 1 + 600119 * epsilon := by
  obtain ⟨s,hs',he⟩ := record_attained (transported x a) i
  rw [K,he]
  exact upper_from h hs hm hs'

theorem drop_bound (h : Ray x a) (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (n : ℕ) (c : ℤ) (hc : ((n : ℝ) + 600119) * epsilon ≤ c) :
    K x a 0 ≤ K x a n + c := by
  have hlt : (K x a 0 : ℝ) < (K x a n : ℝ) + (c : ℝ) + 1 := by
    linarith only [raw_lower h hs 0,raw_loss h n,raw_upper h hs hm n,hc]
  have : K x a 0 < K x a n + c + 1 := by exact_mod_cast hlt
  omega

#print axioms raw_cost
#print axioms raw_loss
#print axioms raw_lower
#print axioms upper_from
#print axioms raw_upper
#print axioms drop_bound
end
end Winding.Translate
