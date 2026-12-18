module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A lower bound for nontrivial positive Collatz cycles

The ordinary map sends an odd x to 3x+1. The halving that follows counts
as another step. We compare paths into a putative cycle and reduce its
period bound to two external inputs, SmallDescent 64 and ReturnChecks.
Neither computation is asserted as a theorem in this file.

The conclusions below give the lower bound 11,115,567,857,750,527, a rule
for arbitrary lengths, and 447 candidate lengths through 200 quadrillion
ordinary steps. The four-length statement is restricted to periods
strictly below twice the lower bound. No existence assertion is made.

The finite checks are specified in integers. The variables z, m and u
denote a start, its scaled grid sample, and a rounded binary mantissa,
respectively. All subtractions on natural numbers stop at zero.
-/

@[expose] public section

namespace Collatz

/-- One ordinary Collatz step. -/
def step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- State after n ordinary steps starting from x. -/
def after : Nat → Nat → Nat
  | x, 0 => x
  | x, n + 1 => after (step x) n

/-- Number of odd inputs in the first n ordinary steps. -/
def oddSteps : Nat → Nat → Nat
  | _, 0 => 0
  | x, n + 1 => if x % 2 = 0 then oddSteps (step x) n else oddSteps (step x) n + 1

end Collatz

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

namespace Collatz
open Winding Winding.Shift Winding.History Winding.Slope

/-- The low byte lies in the crossing window and the first eight steps allow a crossing. -/
def window (m : ℕ) : Prop :=
  96 ≤ m % 256 ∧ m % 256 ≤ 149 ∧ 0 < firstTable (4 * (m / 256 % 64) + 3) 8

/-- An accepted number must visit a value below 2^48 in at most 2048 shortcuts. -/
def returns (m : ℕ) : Prop := ∃ j ≤ 2048, shortcut^[j] (decode m) < 2^48

/-- Batch A. The first part tests 20 initial steps and five blocks.
The remainder uses the 16-step history table F and ten blocks. -/
def baseGrid (F : Table) : Prop :=
  ∀ r < 431166034846567, ∃ u < 2^128, Mantissa 431166034846567 r u ∧
    ∀ b, 47 ≤ b → b < 97 →
      let m := sample u b
      window m → decode m % 3 ≠ 0 →
      (if r < 95107755802624 then
        digit m < firstTable (4 * address m 20 + 3) 20 ∧
        DeviceKeep 3072 (decode m) (initial (digit m)) 5
      else digit m < F (address m 16) ∧
        DeviceKeep 3072 (decode m) (initial (digit m)) 10) → returns m

/-- A moving grid. The row r fixes a residue modulo q. The same rounded
value u must work at all scales b in the half-open interval [lo,hi). -/
def movingGrid (F T : Table) (start stop lo hi : ℕ) (p q c : ℤ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop →
    ∃ u < 2^128, Mantissa q.toNat ((c + p*((r:ℤ) - 16)) % q).toNat u ∧
      ∀ b, lo ≤ b → b < hi →
        let m := sample u b
        window m → decode m % 3 ≠ 0 → digit m < F (address m 16) →
        LocalKeep T (decode m) (initial (digit m)) 10 → returns m

/-- The external finite computations in the paper. The three grids correspond
to A, B through E and F through G. Both threshold tables need local witnesses.
Only their first 16384 and 4096 entries respectively are used. -/
def ReturnChecks : Prop :=
  ∃ F T : Table, Valid 16 F ∧ LocalValid T ∧ baseGrid F ∧
    movingGrid F T 0 2200000005500016 47 101
      (550000000000000 * 683381996816440 - 1)
      (550000000000000 * 431166034846567) 550000005500000 ∧
    movingGrid F T 2200000005500000 4300088629776711 63 104
      355843536792578423977756159879 224512274978537352817333118609 655121731099206

variable {x n : ℕ}

/-- A nontrivial circuit has at most P/Q halvings per odd step. -/
theorem halving_bound (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    (n - oddSteps x n) * 4300088629776831 ≤ oddSteps x n * 6815479227973696 := by sorry

/-- Ordinary steps count the odd operation and its first halving separately. -/
theorem cycle_length (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    4300088629776831 ≤ oddSteps x n ∧
    6815479227973696 ≤ n - oddSteps x n ∧
    11115567857750527 ≤ n := by sorry

/-- The two integer coordinates constrain both counts, even for long returns.
The pairs (Q,P) and (q,p) below have determinant of absolute value one. -/
theorem count_coordinates (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    ∃ u v : ℕ, 1 ≤ u ∧ v < 4 * u ∧
      oddSteps x n = 4300088629776831 * u + 483615324366283 * v ∧
      n - oddSteps x n = 6815479227973696 * u + 766512153894657 * v := by sorry

/-- There are only four possible count pairs below twice the lower bound.
No existence claim is made for any of the four pairs. -/
theorem first_four (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (short : n < 2 * 11115567857750527) :
    ∃ v : ℕ, v < 4 ∧ oddSteps x n = 4300088629776831 + 483615324366283 * v ∧
      n = 11115567857750527 + 1250127478260940 * v := by sorry

end Collatz

namespace Collatz.Candidates

/-- A row u contributes exactly those v in its range. Row zero is empty. -/
def rows : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range 18).sigma fun u => Finset.range (min (4*u) (9*(18-u)))

/-- Ordinary length associated with the pair (u,v). -/
def steps (a : Σ _ : ℕ, ℕ) : ℕ :=
  11115567857750527 * a.1 + 1250127478260940 * a.2

/-- Finite set of candidate lengths through 200 quadrillion ordinary steps. -/
def lengths : Finset ℕ := rows.image steps

/-- This counts distinct possible lengths, not cycles. -/
theorem card : lengths.card = 447 := by sorry

open Winding

/-- Every nontrivial positive return in the stated window belongs to the list. -/
theorem membership {x n : ℕ} (small : SmallDescent 64) (tests : ReturnChecks)
    (hx : 0 < x) (hn : 0 < n) (closed : after x n = x)
    (other : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) (cap : n ≤ 200000000000000000) :
    n ∈ lengths := by sorry

end Collatz.Candidates
