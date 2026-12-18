module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Integer predicates for the finite grid tests. -/

@[expose] public section

namespace Winding

/-- One halving, with 3x+1 performed first if the input is odd. -/
def shortcut (z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- Each odd start strictly between 1 and 2^F eventually drops below itself. -/
def SmallDescent (F : ℕ) : Prop :=
  ∀ z : ℕ, 1 < z → z < 2 ^ F → z % 2 = 1 → ∃ t : ℕ, (shortcut^[t]) z < z

namespace Shift
open Finset

/-- Number of odd inputs in the first j shortcut steps. -/
def oddCount (z j : ℕ) : ℕ := ∑ i ∈ range j, shortcut^[i] z % 2

/-- Numerator of the linear coefficient in j shortcuts, with denominator 2^j. -/
def coeff (z j : ℕ) : ℕ := 3 ^ oddCount z j

/-- The contribution of the additions of one, with the same denominator. -/
def offset (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 ^ (shortcut^[j] z % 2) * offset z j + (shortcut^[j] z % 2) * 2 ^ j

/-- An upper approximation to 2^(127+r/q) with error at most 64. -/
def Mantissa (q r u : ℕ) : Prop :=
  (u - 64) ^ q ≤ 2 ^ (127 * q + r) ∧ 2 ^ (127 * q + r) ≤ u ^ q

/-- Take the leading bits of the upper approximation at scale b. -/
def sample (u b : ℕ) : ℕ := u / 2 ^ (120 - b)

/-- An integer congruent to 3 modulo 4 selected by the sample. -/
def decode (m : ℕ) : ℕ := 4 * (m / 256) + 3

/-- Position in the low-byte interval that can cross the grid. -/
def digit (m : ℕ) : ℕ := m % 256 - 96

/-- Upper allowance for the initial displacement, scaled by 2048. -/
def initial (f : ℕ) : ℕ := 3073 - 32 * f

/-- Twice the shifted affine displacement for a prefix, truncated below at zero. -/
def slack (z j : ℕ) : ℕ := 3 * coeff z j + 2 * offset z j - 3 * 2 ^ j

/-- First low-byte offset rejected by the j-step prefix bound. -/
def limit (z j : ℕ) : ℕ :=
  if slack z j = 0 then 0 else
    (8192 * slack z j + coeff z j) / (256 * coeff z j) + 1

/-- Smallest rejection threshold over the first n prefixes. -/
def firstTable (z : ℕ) : ℕ → ℕ
  | 0 => 54
  | n + 1 => min (firstTable z n) (limit z (n + 1))

/-- Least integer allowance satisfying the twelve prefix inequalities. -/
def creditThreshold (limit r : ℕ) : ℕ :=
  (range 12).sup fun i =>
    let p := coeff r (i + 1)
    let d := limit * 2 ^ (i + 1) - 2048 * offset r (i + 1)
    (d + p - 1) / p

/-- The state after twelve shortcuts, evaluated from its low and high parts. -/
def nextZ (z : ℕ) : ℕ :=
  coeff (z % 4096) 12 * (z / 4096) + shortcut^[12] (z % 4096)

/-- Upper allowance after twelve shortcuts, rounded up. -/
def nextW (z w : ℕ) : ℕ :=
  (coeff (z % 4096) 12 * w + 2048 * offset (z % 4096) 12 + 4095) / 4096

/-- Truncate the state to the bits needed for the remaining N blocks. -/
def reducedJump (z N : ℕ) : ℕ :=
  if N < 5 then nextZ (z % 2 ^ 64) % 2 ^ 64 else nextZ z % 2 ^ 128

/-- Check N blocks of twelve prefixes. At large allowances keep the start for the return test. -/
def DeviceKeep (limit z w : ℕ) : ℕ → Prop
  | 0 => True
  | N + 1 => creditThreshold limit (z % 4096) ≤ w ∧
      (2 ^ 43 ≤ w ∨ DeviceKeep limit (reducedJump z N)
        (nextW z w) N)

end Shift

namespace History
open Shift

/-- A proposed alternative path, encoded by length, initial low bits and a residue modulo three. -/
structure Trace where
  len : ℕ
  bits : ℕ
  trit : ℕ

/-- A path of at most L shortcuts with fewer odd inputs and the same endpoint residue. -/
def Match (L r : ℕ) (a : Trace) : Prop :=
  a.len ≤ L ∧ a.bits < 2^a.len ∧ 1 ≤ a.trit ∧ a.trit ≤ 2 ∧
  oddCount a.bits a.len < oddCount r L ∧
  offset r L ≡ 2^(L-a.len) *
    (coeff a.bits a.len * a.trit + offset a.bits a.len) [MOD 3 * coeff a.bits a.len]

/-- Shifted offset of the alternative path at the L-step scale. -/
def weight (L : ℕ) (a : Trace) : ℕ :=
  2^(L-a.len) * (2 * offset a.bits a.len + 3 * coeff a.bits a.len)

/-- An integer threshold for each residue. Only a finite prefix is used. -/
abbrev Table := ℕ → ℕ

/-- A compatible path witnesses rejection at threshold f. -/
def Reject (L r f : ℕ) (a : Trace) : Prop :=
  Match L r a ∧
  2 * (coeff r L * initial f + 2048 * offset r L) < 2048 * weight L a

/-- Every threshold below the prefix bound has a witness. -/
def Valid (L : ℕ) (F : Table) : Prop :=
  ∀ i < 2^(L-2), firstTable (4*i+3) L ≤ F i ∨ ∃ a, Reject L (4*i+3) (F i) a

/-- Index the low L bits after removing the fixed final two bits. -/
def address (m L : ℕ) := m / 256 % 2^(L-2)

end History

namespace Slope
open History Shift

/-- A witness for the last allowance rejected in a twelve-step block. -/
def LocalRow (r T : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ 12 ∧ ∃ t : Trace,
    (t = ⟨0,0,1⟩ ∨ Match j (r % 2^j) t) ∧
    2 * (coeff r j * (T-1) + 2048 * offset r j) ≤ 2048 * weight j t

/-- Local thresholds have a bounded range and a witness in every row. -/
def LocalValid (T : Table) : Prop :=
  ∀ r < 4096, T r < 2^24 ∧ LocalRow r (T r)

/-- Use the witnessed threshold at each twelve-step block, keeping large allowances. -/
def LocalKeep (T : Table) (z w : ℕ) : ℕ → Prop
  | 0 => True
  | N+1 => T (z % 4096) ≤ w ∧
      (2^43 ≤ w ∨ LocalKeep T (reducedJump z N) (nextW z w) N)

end Slope
end Winding
