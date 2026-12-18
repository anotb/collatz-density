import Winding
import LogIntervals

/-!
# Conditional period bounds from finite descent

The finite checks use the shortcut map. The ordinary map counts the odd
operation and its first halving separately. The two numerical corollaries
require no imported numerical assumptions about logarithms.
-/

namespace Winding
open Finset Real

def ordinary (z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else 3 * z + 1

def shortcut (z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- The small-input verification needs only descent, and only on odd inputs. -/
def SmallDescent (F : ℕ) : Prop :=
  ∀ z : ℕ, 1 < z → z < 2 ^ F → z % 2 = 1 → ∃ t : ℕ, (shortcut^[t]) z < z

/-- Exact finite candidate condition. Each grid point has at most one such z. -/
def GridDescent (F B : ℕ) (q : ℤ) : Prop :=
  ∀ b : ℕ, F ≤ b → b < B → ∀ r : ℤ, 0 ≤ r → r < q →
  ∀ z : ℕ, z % 2 = 1 → z % 3 ≠ 0 →
  (z : ℝ) < 2 ^ b * grid q r → 2 ^ b * grid q r - z < 1 / 3 →
    ∃ t : ℕ, (shortcut^[t]) z < 2 ^ F

/-- An upper-rounded search suffices for the exact finite condition. -/
theorem of_rounded_descent {F B : ℕ} {q : ℤ} (u : ℕ → ℤ → ℝ)
    (henclose : ∀ b, F ≤ b → b < B → ∀ r, 0 ≤ r → r < q →
      2 ^ b * grid q r ≤ u b r ∧ u b r - 2 ^ b * grid q r ≤ 1 / 1024)
    (hscan : ∀ b, F ≤ b → b < B → ∀ r, 0 ≤ r → r < q →
      ∀ z : ℕ, z % 2 = 1 → z % 3 ≠ 0 →
      ⌊128 * u b r⌋₊ / 128 = z → ⌊128 * u b r⌋₊ % 128 ≤ 42 →
      ∃ t : ℕ, (shortcut^[t]) z < 2 ^ F) : GridDescent F B q := by
  intro b hf hb r hr hq z ho hm hlo hgap
  obtain ⟨hle, herr⟩ := henclose b hf hb r hr hq
  obtain ⟨hz, hbits⟩ := rounded_filter hlo hgap hle herr
  exact hscan b hf hb r hr hq z ho hm hz hbits

variable {k F B : ℕ} {x a : ℕ → ℕ} {p q : ℤ}

private theorem next_index (C : Cycle k x a) {i : ℕ} (hi : i < k) :
    ∃ j < k, x (i + 1) = x j := by
  by_cases h : i + 1 < k
  · exact ⟨i + 1, h, rfl⟩
  · exact ⟨0, C.length_pos, by rw [show i + 1 = k by omega, C.closed]⟩

/-- A nontrivial odd cycle cannot visit one. -/
private theorem large (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) : ∀ i < k, 1 < x i := by
  have forward (i : ℕ) (hi : i < k) (hx : x i = 1) : x (i + 1) = 1 := by
    obtain ⟨j, hj, he⟩ := next_index C hi
    have h := C.step i hi
    rw [hx, he] at h
    have hd : x j ∣ 4 := ⟨2 ^ a i, by rw [mul_comm, h]⟩
    have hm := Nat.le_of_dvd (by decide : 0 < 4) hd
    have := ho j hj
    rw [he]
    by_contra hne
    rw [show x j = 3 by omega] at h
    omega
  have propagate (u : ℕ) (hu : x u = 1) : ∀ v, u ≤ v → v ≤ k → x v = 1 := by
    intro v huv
    induction v, huv using Nat.le_induction with
    | base => exact fun _ => hu
    | succ v _ ih =>
      intro hv
      exact forward v hv (ih (by omega))
  intro i hi
  by_contra! h
  have hx := C.positive i hi
  have hk := propagate i (by omega) k hi.le le_rfl
  rw [C.closed] at hk
  obtain ⟨j, hj, hjx⟩ := hnt
  have := propagate 0 hk j (Nat.zero_le _) hj.le
  omega

private theorem ordinary_twice (z : ℕ) : ordinary (2 * z) = z := by
  unfold ordinary
  split <;> omega

private theorem halve (d z : ℕ) : ordinary^[d] (2 ^ d * z) = z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ordinary_twice, ih]

/-- Read an accelerated path on the ordinary clock. -/
theorem ordinary_at (ho : ∀ i < k, x i % 2 = 1)
    (ha : ∀ i < k, 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    ∀ j ≤ k, ordinary^[j + clock j a] (x 0) = x j := by
  intro j
  induction j with
  | zero => simp [clock]
  | succ j ih =>
    intro hj
    have he : j + 1 + clock (j + 1) a = a j + 1 + (j + clock j a) := by
      unfold clock
      rw [sum_range_succ]
      omega
    rw [he, Function.iterate_add_apply, ih (by omega), Function.iterate_succ_apply]
    rw [show ordinary (x j) = 2 ^ a j * x (j + 1) by
          rw [ordinary, ho j hj, ite_eq_right (by decide), ha j hj], halve]

/-- These k odd departures close after k + n steps of the ordinary map. -/
theorem ordinary_returns (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1) :
    ordinary^[k + clock k a] (x 0) = x 0 :=
  (ordinary_at ho C.step k le_rfl).trans C.closed

private theorem shortcut_closed {P : ℕ → Prop} (closed : ∀ z, P z → P (ordinary z))
    {u : ℕ} (hu : P u) (t : ℕ) : P (shortcut^[t] u) := by
  have hshortcut : ∀ z, P z → P (shortcut z) := by
    intro z hz
    by_cases he : z % 2 = 0
    · have := closed z hz
      simpa only [ordinary, shortcut, ite_eq_left he] using this
    · have hh : (3 * z + 1) % 2 = 0 := by omega
      have := closed _ (closed z hz)
      simpa only [ordinary, shortcut, ite_eq_right he, ite_eq_left hh] using this
  induction t with
  | zero => exact hu
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hshortcut _ ih

/-- Every shortcut iterate of a departure is a power of two times a departure.
This turns a finite descent into a contradiction without an assumption on the
ordering of the cycle values. -/
private theorem orbit_lower (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    {M : ℕ} (hm : ∀ j < k, M ≤ x j) {i : ℕ} (hi : i < k) (t : ℕ) :
    M ≤ shortcut^[t] (x i) := by
  let P : ℕ → Prop := fun z => ∃ j < k, ∃ d : ℕ, z = 2 ^ d * x j
  have closed : ∀ z, P z → P (ordinary z) := by
    rintro z ⟨j, hj, d, rfl⟩
    cases d with
    | zero =>
      obtain ⟨w, hw, he⟩ := next_index C hj
      refine ⟨w, hw, a j, ?_⟩
      rw [pow_zero, one_mul, ordinary, ho j hj, ite_eq_right (by decide), ← C.step j hj, he]
    | succ d =>
      refine ⟨j, hj, d, ?_⟩
      rw [pow_succ', mul_assoc, ordinary_twice]
  have ht := shortcut_closed (P := P) closed (u := x i) ⟨i, hi, 0, by simp⟩ t
  obtain ⟨j, hj, d, he⟩ := ht
  rw [he]
  exact (hm j hj).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem departure_floor (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent F) :
    ∀ i < k, 2 ^ F ≤ x i := by
  obtain ⟨j, hj, hm⟩ := exists_min_image (range k) x (nonempty_range_iff.mpr C.length_pos.ne')
  have hmin : ∀ t < k, x j ≤ x t := fun t ht => hm t (mem_range.mpr ht)
  have hj' := mem_range.mp hj
  have hbase : 2 ^ F ≤ x j := by
    by_contra! h
    obtain ⟨t, ht⟩ := hsmall (x j) (large C ho hnt j hj') h (ho j hj')
    exact ht.not_ge (orbit_lower C ho hmin hj' t)
  exact fun i hi => hbase.trans (hmin i hi)

/-- A departure avoiding the floor forever cannot cross the grid.
The unit condition is automatic after the first accelerated step. -/
theorem avoids_grid {z : ℕ} (ho : z % 2 = 1) (hm : z % 3 ≠ 0) (hq : 0 < q)
    (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q) (hgrid : GridDescent F B q)
    (hst : ∀ t : ℕ, 2 ^ F ≤ shortcut^[t] z)
    (j : ℤ) (hlo : (z : ℝ) < grid q j) : 3 * (z : ℝ) + 1 < grid q (j + p) := by
  by_contra! hhi
  obtain ⟨hgap, hb⟩ := boundary_cap hq hcap hlo hhi
  have hf : 2 ^ F ≤ z := hst 0
  have hlow : (2 : ℝ) ^ F ≤ z := by exact_mod_cast hf
  obtain ⟨b, hfb, hbb, r, hr, hrq, he⟩ := dyadic_grid hq (hlow.trans_lt hlo) hb
  rw [he] at hlo hgap
  obtain ⟨t, ht⟩ := hgrid b hfb hbb r hr hrq z ho hm hlo hgap
  exact ht.not_ge (hst t)

theorem rate_cap (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hq : 0 < q)
    (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q)
    (hsmall : SmallDescent F) (hgrid : GridDescent F B q) :
    (clock k a : ℤ) * q ≤ (k : ℤ) * p := by
  by_contra! h
  have hf := departure_floor C ho hnt hsmall
  obtain ⟨i, hi, j, hlo, hhi⟩ := crossing C hq h
  exact hhi.not_gt (avoids_grid (ho i hi) (unit_mod_three C hi) hq hcap hgrid
    (orbit_lower C ho hf hi) j hlo)

/-- In a unimodular interval (u/v, p/q] the endpoint is the unique first
possibility. The next possible count is separated by at least v. -/
theorem farey {u v n m p q : ℤ} (hu : 0 ≤ u) (hv : 0 < v) (hp : 0 ≤ p)
    (hvq : v ≤ q) (hdet : p * v - q * u = 1)
    (hlo : m * u < n * v) (hhi : n * q ≤ m * p) :
    q ≤ m ∧ p ≤ n ∧ (m = q ∧ n = p ∨ q + v ≤ m) := by
  let d := n * v - m * u
  let e := m * p - n * q
  have hd : 1 ≤ d := by unfold d; omega
  have he : 0 ≤ e := by unfold e; omega
  have hq : 0 ≤ q := hv.le.trans hvq
  have hm : m = d * q + e * v := by
    calc
      m = m * (p * v - q * u) := by rw [hdet, mul_one]
      _ = d * q + e * v := by unfold d e; ring
  have hn : n = d * p + e * u := by
    calc
      n = n * (p * v - q * u) := by rw [hdet, mul_one]
      _ = d * p + e * u := by unfold d e; ring
  have hdq : q ≤ d * q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd hq
  have hdp : p ≤ d * p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd hp
  have hev := mul_nonneg he hv.le
  have heu := mul_nonneg he hu
  refine ⟨by omega, by omega, ?_⟩
  by_cases hz : e = 0
  · by_cases hone : d = 1
    · left
      simp only [hone, hz, one_mul, zero_mul, add_zero] at hm hn
      exact ⟨hm, hn⟩
    · have hh := mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) hq
      right
      omega
  · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ e by omega) hv.le
    right
    omega

/-- A rate cap and a lower neighbor give odd, halving, and ordinary counts. -/
theorem period_bound (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 < v)
    (hp : 0 ≤ p) (hvq : v ≤ q) (hdet : p * v - q * u = 1)
    (hlow : (u : ℝ) * log 2 ≤ v * log 3)
    (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q)
    (hsmall : SmallDescent F) (hgrid : GridDescent F B q) :
    q ≤ (k : ℤ) ∧ p ≤ (clock k a : ℤ) ∧
    p + q ≤ ((k + clock k a : ℕ) : ℤ) ∧
    ((k : ℤ) = q ∧ (clock k a : ℤ) = p ∨ q + v ≤ (k : ℤ)) := by
  have hlo := lower_rate C hv hlow
  have hhi := rate_cap C ho hnt (hv.trans_le hvq) hcap hsmall hgrid
  obtain ⟨hk, hn, halt⟩ := farey hu hv hp hvq hdet hlo hhi
  exact ⟨hk, hn, by omega, halt⟩

/-- Uniform bound on the accumulated logarithmic correction in every window
of an odd path staying above the floor. A window starting at the initial date
needs that date to be a unit modulo three. All later windows need no extra test. -/
theorem escaping_window (ho : ∀ i, x i % 2 = 1)
    (ha : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hq : 0 < q) (hcap : (q : ℝ) < 3 * 2 ^ B * excess p q)
    (hgrid : GridDescent F B q) (hst : ∀ t : ℕ, 2 ^ F ≤ ordinary^[t] (x 0))
    (s L : ℕ) (hs : 0 < s ∨ x 0 % 3 ≠ 0) :
    ∑ i ∈ range L, log (1 + 1 / (3 * (x (s + i) : ℝ))) <
      L * ((p : ℝ) * log 2 / q - log 3) + log 2 / q := by
  apply segment_price (x := fun i => x (s + i)) (a := fun i => a (s + i)) hq
  · intro i _
    have := ho (s + i)
    change 0 < x (s + i)
    omega
  · intro i _
    exact ha (s + i)
  intro i _
  have hm : x (s + i) % 3 ≠ 0 := by
    cases he : s + i with
    | zero =>
      have hs' : s = 0 := by omega
      exact hs.resolve_left (by omega)
    | succ j => exact next_unit (ha j)
  apply avoids_grid (ho _) hm hq hcap hgrid
  let P : ℕ → Prop := fun z => ∀ t : ℕ, 2 ^ F ≤ ordinary^[t] z
  have closed : ∀ z, P z → P (ordinary z) := by
    intro z hz t
    exact (Function.iterate_succ_apply ordinary t z) ▸ hz (t + 1)
  have hx : P (x (s + i)) := by
    intro t
    have he := ordinary_at (k := s + i) (a := a) (fun j _ => ho j)
      (fun j _ => ha j) (s + i) le_rfl
    rw [← he, ← Function.iterate_add_apply]
    exact hst _
  intro t
  exact shortcut_closed closed hx t 0

/-- Exact estimates for the 79-bit row, including the window coefficients. -/
theorem estimates79 :
    (1193652440098 : ℝ) * log 2 ≤ 753110839881 * log 3 ∧
    (890638885193 : ℝ) < 3 * 2 ^ 79 * excess 1411629234715 890638885193 ∧
    (1411629234715 : ℝ) * log 2 / 890638885193 - log 3 < 875432246701 / 10 ^ 36 ∧
    log 2 / 890638885193 < 778258385170036047864018 / 10 ^ 36 := by
  obtain ⟨hl₂, hu₂, hl₃, hu₃⟩ := log_intervals
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hu₂, hl₃]
  · norm_num [excess]
    linarith only [hl₂, hu₃]
  · linarith only [hu₂, hl₃]
  · linarith only [hu₂]

/-- The 79-bit grid. Both assumptions are finite descent assertions. -/
theorem period79 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 79 890638885193) :
    890638885193 ≤ k ∧ 1411629234715 ≤ clock k a ∧
    2302268119908 ≤ k + clock k a ∧
    (k = 890638885193 ∧ clock k a = 1411629234715 ∨ 1643749725074 ≤ k) := by
  have hb := period_bound C ho hnt (u := 1193652440098) (v := 753110839881)
    (p := 1411629234715) (q := 890638885193) (B := 79)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    estimates79.1 estimates79.2.1 hsmall hgrid
  omega

theorem window79 (ho : ∀ i, x i % 2 = 1)
    (ha : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgrid : GridDescent 48 79 890638885193)
    (hst : ∀ t : ℕ, 2 ^ 48 ≤ ordinary^[t] (x 0))
    (s L : ℕ) (hs : 0 < s ∨ x 0 % 3 ≠ 0) :
    ∑ i ∈ range L, log (1 + 1 / (3 * (x (s + i) : ℝ))) <
      ((L : ℝ) * 875432246701 + 778258385170036047864018) / 10 ^ 36 := by
  obtain ⟨_, hcap, hp, hb⟩ := estimates79
  have h := escaping_window ho ha (q := 890638885193) (p := 1411629234715)
    (by decide) hcap hgrid hst s L hs
  simp only [Int.cast_ofNat] at h
  linarith only [h, mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) L), hb]

/-- Exact estimates for the 88-bit row, including the window coefficients. -/
theorem estimates88 :
    (9767196315401 : ℝ) * log 2 ≤ 6162414764360 * log 3 ∧
    (11571718688839 : ℝ) < 3 * 2 ^ 88 * excess 18340740190704 11571718688839 ∧
    (18340740190704 : ℝ) * log 2 / 11571718688839 - log 3 < 1114500196 / 10 ^ 36 ∧
    log 2 / 11571718688839 < 59900106388560101864553 / 10 ^ 36 := by
  obtain ⟨hl₂, hu₂, hl₃, hu₃⟩ := log_intervals
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hu₂, hl₃]
  · norm_num [excess]
    linarith only [hl₂, hu₃]
  · linarith only [hu₂, hl₃]
  · linarith only [hu₂]

/-- The 88-bit grid. Both assumptions are finite descent assertions. -/
theorem period88 (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hnt : ∃ i < k, 1 < x i) (hsmall : SmallDescent 48)
    (hgrid : GridDescent 48 88 11571718688839) :
    11571718688839 ≤ k ∧ 18340740190704 ≤ clock k a ∧
    29912458879543 ≤ k + clock k a ∧
    (k = 11571718688839 ∧ clock k a = 18340740190704 ∨ 17734133453199 ≤ k) := by
  have hb := period_bound C ho hnt (u := 9767196315401) (v := 6162414764360)
    (p := 18340740190704) (q := 11571718688839) (B := 88)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    estimates88.1 estimates88.2.1 hsmall hgrid
  omega

theorem window88 (ho : ∀ i, x i % 2 = 1)
    (ha : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgrid : GridDescent 48 88 11571718688839)
    (hst : ∀ t : ℕ, 2 ^ 48 ≤ ordinary^[t] (x 0))
    (s L : ℕ) (hs : 0 < s ∨ x 0 % 3 ≠ 0) :
    ∑ i ∈ range L, log (1 + 1 / (3 * (x (s + i) : ℝ))) <
      ((L : ℝ) * 1114500196 + 59900106388560101864553) / 10 ^ 36 := by
  obtain ⟨_, hcap, hp, hb⟩ := estimates88
  have h := escaping_window ho ha (q := 11571718688839) (p := 18340740190704)
    (by decide) hcap hgrid hst s L hs
  simp only [Int.cast_ofNat] at h
  linarith only [h, mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) L), hb]

#print axioms of_rounded_descent
#print axioms ordinary_returns
#print axioms departure_floor
#print axioms rate_cap
#print axioms farey
#print axioms period_bound
#print axioms period79
#print axioms period88
#print axioms escaping_window
#print axioms window79
#print axioms window88

end Winding
