import ShiftRotation

/-!
# A binary tree for the first coefficient drop

After d bits the possible sources and their images are a+w*i and
y+g*i with w=2^d and g=3^J. At the first g<w it suffices to test
the least source a. Otherwise split i by parity and continue.
-/

namespace Winding.FirstPocket

def tree (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, a, y, w, g =>
    if g < w then decide (y < a)
    else tree cap f a (shortcut y) (2*w) (g * 3^(y%2)) &&
      (decide (cap ≤ a+w) ||
       tree cap f (a+w) (shortcut (y+g)) (2*w) (g * 3^((y+g)%2)))

#print axioms tree

end Winding.FirstPocket
