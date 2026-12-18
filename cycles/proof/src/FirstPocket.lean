import PocketCheck

/-!
# No protected coefficient contraction below 2^19

The checked tree proves actual strict descent at the first coefficient
drop in every class. This excludes any coefficient drop, even a later
one, before the first physical descent.
-/

namespace Winding.FirstPocket

private theorem image (y g u : ℕ) :
    shortcut (y + g*(2*u)) = shortcut y + g*3^(y%2)*u := by
  have e : (y + g*(2*u))%2 = y%2 := by
    rw [show g*(2*u) = 2*(g*u) by ring]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Shift.shortcut_eq, e, Nat.mul_add 2, Shift.shortcut_eq y]
  ring

theorem sound {x t cap : ℕ} (hu : x < cap)
    (cross : (3:ℕ)^Shift.oddCount x t < 2^t)
    (stay : ∀ i ≤ t, x ≤ shortcut^[i] x) :
    ∀ f d a y w g i : ℕ, d ≤ t → x = a + w*i → shortcut^[d] x = y + g*i →
      2^d = w → 3^Shift.oddCount x d = g → tree cap f a y w g = true → False := by
  intro f
  induction f with
  | zero =>
    intro d a y w g i hd ha hy hw hg good
    simp [tree] at good
  | succ f ih =>
    intro d a y w g i hd ha hy hw hg good
    rw [tree] at good
    split at good
    · rename_i hlt
      have hy' : y < a := of_decide_eq_true good
      have hle := stay d hd
      have := Nat.mul_le_mul_right i hlt.le
      omega
    · rename_i hge
      have hd' : d+1 ≤ t := by
        by_contra! hh
        have hdt : d = t := by omega
        subst t
        exact hge (by rw [← hw, ← hg]; exact cross)
      have step (a' y' u : ℕ) (ha' : x = a' + w*(2*u))
          (hy' : shortcut^[d] x = y' + g*(2*u))
          (pass : tree cap f a' (shortcut y') (2*w) (g*3^(y'%2)) = true) : False := by
        apply ih (d+1) a' (shortcut y') (2*w) (g*3^(y'%2)) u hd' _ _ _ _ pass
        · exact ha'.trans (by ring)
        · rw [Function.iterate_succ_apply', hy', image]
        · rw [pow_succ', hw]
        · have e : shortcut^[d] x % 2 = y'%2 := by
            rw [hy', show g*(2*u) = 2*(g*u) by ring]
            omega
          rw [Shift.oddCount_succ, pow_add, hg, e]
      rw [Bool.and_eq_true, Bool.or_eq_true] at good
      by_cases he : i%2 = 0
      · have hi : i = 2*(i/2) := by omega
        exact step a y (i/2) (ha.trans (congrArg (fun q => a + w*q) hi))
          (hy.trans (congrArg (fun q => y + g*q) hi)) good.1
      · have hi : i = 1+2*(i/2) := by omega
        have h1 : x = a+w + w*(2*(i/2)) := ha.trans (by
          conv => lhs; rw [hi]
          ring)
        have h2 : shortcut^[d] x = y+g + g*(2*(i/2)) := hy.trans (by
          conv => lhs; rw [hi]
          ring)
        rcases good.2 with hh | hh
        · have := of_decide_eq_true hh
          omega
        · exact step (a+w) (y+g) (i/2) h1 h2 hh

theorem pocket {x t : ℕ} (hx : 1 < x) (hu : x < 2^19) (ht : 0 < t)
    (cross : (3:ℕ)^Shift.oddCount x t < 2^t)
    (stay : ∀ i ≤ t, x ≤ shortcut^[i] x) : False := by
  have h : x = 2 + 1*(x-2) := by omega
  exact sound hu cross stay 180 0 2 2 1 1 (x-2) ht.le h h rfl (by simp) checked

#print axioms sound
#print axioms pocket

end Winding.FirstPocket
