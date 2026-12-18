import LowerMath

/-!
# Necessary tests on twelve incoming odd updates

At depth i a residue modulo 3^(13-i) suffices. A candidate predecessor
must be a unit even at the twelfth step. All exponents and residues in
the test are bounded. The proof permits repeated vertices.
-/

namespace Winding.Lower

def Past (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, z => z % 3 ≠ 0
  | n + 1, i, s, z => z % 3 ≠ 0 ∧
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 48 ∧ 2 ^ (s + e) ≤ 2 ^ (d + 2) * 3 ^ i ∧
    ∃ w < 3 ^ (n + 1), 2 ^ e * z ≡ 3 * w + 1 [MOD 3 ^ (n + 2)] ∧
      Past d n (i + 1) (s + e) w

private abbrev D : ℕ := 3 * 2 ^ 48

/-- Integer separation absorbs both the base displacement and the
additive errors accumulated in twelve inverse updates. -/
private theorem gap {B x A T : ℕ} (hlarge : D ≤ B) (hnear : B ≤ x + 12)
    (ht : T ≤ 2 ^ 16 * 3 ^ 11)
    (h : A * x * D ≤ T * B * D + 12 * (A * x)) : A ≤ T := by
  by_contra! hbad
  have hg : 24 * (T + 1) < D := by unfold D; omega
  have hb : 0 < B := lt_of_lt_of_le (by decide : 0 < D) hlarge
  have h₁ : A * x * (D - 12) ≤ T * B * D := by
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.mul_comm (A * x) 12]
    omega
  have h₂ : (T + 1) * B * (D - 12) ≤ A * x * (D - 12) + 12 * (T + 1) * B := by
    calc
      _ ≤ (T + 1) * (x + 12) * (D - 12) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnear)
      _ = (T + 1) * x * (D - 12) + 12 * (T + 1) * (D - 12) := by ring
      _ ≤ _ := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbad))
        (Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hlarge))
  have h₃ := Nat.mul_lt_mul_of_pos_right hg hb
  have h₄ : (T + 1) * B * D = (T + 1) * B * (D - 12) + 12 * (T + 1) * B := by
    norm_num [D]
    ring
  nlinarith only [h₁, h₂, h₃, h₄]

variable {k : ℕ} {x a : ℕ → ℕ}

private theorem predecessor (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    {t : ℕ} (ht : t < k) :
    ∃ l < k, 1 ≤ a l ∧ 2 ^ a l * x t = 3 * x l + 1 := by
  obtain ⟨l, hl, hv⟩ : ∃ l < k, x (l + 1) = x t := by
    cases t with
    | zero =>
      exact ⟨k - 1, by omega, by rw [Nat.sub_add_cancel C.length_pos, C.closed]⟩
    | succ t => exact ⟨t, by omega, rfl⟩
  have he := C.step l hl
  rw [hv] at he
  refine ⟨l, hl, ?_, he⟩
  by_contra! h
  rw [show a l = 0 by omega, pow_zero, one_mul] at he
  have hodd := ho t ht
  have hlast := ho l hl
  omega

private theorem past_aux (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hf : ∀ i < k, 2 ^ 48 ≤ x i) (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100)
    {B z d : ℕ} (hB : D ≤ B) (hnear : B ≤ z + 12) (hprod : B * 2 ^ (d + 2) = 2 ^ 100)
    (hd : d < 15) (n i s t : ℕ) (ht : t < k) (hn : n + i = 12)
    (hlo : 3 ^ i * x t ≤ 2 ^ s * z)
    (hhi : 2 ^ s * z * D ≤ 3 ^ i * x t * D + i * (2 ^ s * z)) :
    Past d n i s (x t % 3 ^ (n + 1)) := by
  induction n generalizing i s t with
  | zero =>
    simp only [Past, zero_add, pow_one, Nat.mod_mod]
    exact unit_mod_three C ht
  | succ n ih =>
    rw [Past]
    have hdiv : 3 ∣ 3 ^ (n + 1 + 1) := dvd_pow_self _ (by omega)
    refine ⟨by rw [Nat.mod_mod_of_dvd _ hdiv]; exact unit_mod_three C ht, ?_⟩
    obtain ⟨l, hl, hepos, he⟩ := predecessor C ho ht
    have he' : 3 ^ i * (3 * x l + 1) ≤ 2 ^ (s + a l) * z := by
      rw [← he, pow_add]
      calc
        _ = 2 ^ a l * (3 ^ i * x t) := by ring
        _ ≤ 2 ^ a l * (2 ^ s * z) := Nat.mul_le_mul_left _ hlo
        _ = _ := by ring
    have hD : 3 ^ i * D ≤ 2 ^ (s + a l) * z := by
      apply le_trans _ he'
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 3 (hf l hl)).trans (Nat.le_succ _))
    have hnext : 2 ^ (s + a l) * z * D ≤
        3 ^ (i + 1) * x l * D + (i + 1) * (2 ^ (s + a l) * z) := by
      calc
        _ = 2 ^ a l * (2 ^ s * z * D) := by rw [pow_add]; ring
        _ ≤ 2 ^ a l * (3 ^ i * x t * D + i * (2 ^ s * z)) := Nat.mul_le_mul_left _ hhi
        _ = 3 ^ i * (2 ^ a l * x t) * D + i * (2 ^ (s + a l) * z) := by rw [pow_add]; ring
        _ = 3 ^ (i + 1) * x l * D + i * (2 ^ (s + a l) * z) + 3 ^ i * D := by
          rw [he, pow_succ]; ring
        _ ≤ _ := by
          rw [Nat.add_mul i 1, one_mul, ← Nat.add_assoc]
          exact Nat.add_le_add (le_refl _) hD
    have hc : 2 ^ (d + 2) * 3 ^ i ≤ 2 ^ 16 * 3 ^ 11 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have bound : 2 ^ (s + a l) ≤ 2 ^ (d + 2) * 3 ^ i := by
      apply gap hB hnear hc
      refine hnext.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by omega)))
      calc
        _ = 3 ^ i * (3 * x l) * D := by rw [pow_succ]; ring
        _ ≤ 3 ^ i * 2 ^ 100 * D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := peak l hl; omega))
        _ = _ := by rw [← hprod]; ring
    have hcut : s + a l ≤ 48 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((bound.trans hc).trans (by decide : 2 ^ 16 * 3 ^ 11 ≤ 2 ^ 48))
    refine ⟨a l, hepos, by omega, bound, x l % 3 ^ (n + 1), Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · have hleft := (Nat.mod_modEq (x t) (3 ^ (n + 2))).mul_left (2 ^ a l)
      have hright := ((Nat.mod_modEq (x l) (3 ^ (n + 1))).mul_left' 3).add_right 1
      rw [← pow_succ'] at hright
      rw [he] at hleft
      exact hleft.trans hright.symm
    · apply ih (i+1) (s+a l) l hl (by omega) _ hnext
      exact le_trans (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)) he'

theorem past_test (C : Cycle k x a) (ho : ∀ i < k, x i % 2 = 1)
    (hf : ∀ i < k, 2 ^ 48 ≤ x i) (peak : ∀ i < k, 3 * x i + 1 ≤ 2 ^ 100)
    {b d t : ℕ} (hb : b + d = 97) (hd : d < 15) (ht : t < k)
    (hnear : 2 ^ (b + 1) ≤ x t + 12) :
    Past d 12 0 0 (x t % 3 ^ 13) := by
  have hB : D ≤ 2 ^ (b + 1) :=
    le_trans (by decide : D ≤ 2 ^ 84) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : 2 ^ (b + 1) * 2 ^ (d + 2) = (2 : ℕ) ^ 100 := by
    rw [← pow_add, show b + 1 + (d + 2) = 100 by omega]
  exact past_aux C ho hf peak hB hnear hprod hd 12 0 0 t ht rfl (by simp) (by simp)

#print axioms past_test
end Winding.Lower
