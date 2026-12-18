import LocalBlock
import HistoryEval

/-!
# Kernel verification of the local price plane

Each 85-bit cell starts with the two little-endian device words.
The remaining 21 bits hold a prefix length and an incoming trace.
The checker validates the multiplier and endpoint fields in addition
to the 24-bit price. The witness bits never enter the scan.
-/
namespace Winding.Slope.Plane
open History Shift
open History.Eval (frame frame_eq)

def threshold (m : ℕ) := m / 1048576 % 4096 + 4096 * (m / 4503599627370496 % 4096)

def Fields (r m : ℕ) : Prop :=
  m < 2^64 ∧ m % 1048576 = coeff r 12 ∧
  m / 4294967296 % 1048576 = shortcut^[12] r ∧
  threshold m < 2^24 ∧ LocalRow r (threshold m)

def trace (n : ℕ) : Trace := ⟨n / 16 % 16, n / 256 % 4096, 1 + n / 1048576 % 2⟩

def test (r data : ℕ) : Bool :=
  let m := data % 2^64
  let n := data / 2^64
  let j := n % 16
  let t := trace n
  let x := frame r j
  let y := frame t.bits t.len
  let z := frame r 12
  let p := 3^y.odds
  let scale := 2^(j-t.len)
  decide (m % 1048576 = 3^z.odds) &&
  decide (m / 4294967296 % 1048576 = z.x) &&
  decide (0 < j) && decide (j ≤ 12) &&
  ((decide (t.len = 0) && decide (t.bits = 0) && decide (t.trit = 1)) ||
   (decide (t.len ≤ j) && decide (t.bits < 2^t.len) &&
    decide (1 ≤ t.trit) && decide (t.trit ≤ 2) &&
    decide (y.odds < x.odds) &&
    decide (x.c % (3*p) = (scale*(p*t.trit+y.c)) % (3*p)))) &&
  decide (2*(3^x.odds * (threshold m - 1) + 2048*x.c) ≤ 2048*(scale*(2*y.c+3*p)))

theorem test_sound {r data : ℕ} (h : test r data = true) : Fields r (data%2^64) := by
  unfold test at h
  simp only [frame_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,he⟩,hj⟩,hj'⟩,hw⟩,hprice⟩ := h
  let j := data / 2^64 % 16
  let t := trace (data / 2^64)
  refine ⟨Nat.mod_lt _ (by positivity),hp,he,by unfold threshold; omega,
    j,hj,hj',t,?_,hprice⟩
  rcases hw with ⟨⟨hs,hb⟩,hu⟩ | ⟨⟨⟨⟨⟨hs,hb⟩,hm⟩,hm'⟩,ho⟩,hd⟩
  · left
    change t.len = 0 at hs
    change t.bits = 0 at hb
    change t.trit = 1 at hu
    exact (show t = ⟨t.len,t.bits,t.trit⟩ from rfl).trans (by rw [hs,hb,hu])
  right
  obtain ⟨_,h₁,h₂⟩ := low_word (z := r) (L := j) rfl
  unfold Match
  rw [← h₁,← h₂]
  exact ⟨hs,hb,hm,hm',ho,hd⟩

def radix : ℕ := 2^85

def run (base data : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => test base data && run (base+1) (data/radix) n

theorem run_sound {base data n : ℕ} (h : run base data n = true) :
    ∀ j < n, Fields (base+j) (data / radix^j % 2^64) := by
  induction n generalizing base data with
  | zero => intro _ h'; omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using test_sound h.1
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show base+j.succ = base+1+j by omega]
      exact ih h.2 _ (by omega)

structure Checked (base n : ℕ) where
  get : ℕ → ℕ
  ok : ∀ j < n, Fields (base+j) (get j)

def page (base n data : ℕ) (proof : run base data n = true) : Checked base n :=
  ⟨fun j => data / radix^j % 2^64, run_sound proof⟩

def join {base n m : ℕ} (a : Checked base n) (b : Checked (base+n) m) :
    Checked base (n+m) where
  get j := if j < n then a.get j else b.get (j-n)
  ok j hj := by
    split
    · exact a.ok j (by assumption)
    · rw [show base+j = base+n+(j-n) by omega]
      exact b.ok _ (by omega)

theorem valid (x : Checked 0 4096) : LocalValid (fun r => threshold (x.get r)) := by
  intro r hr
  have h := (x.ok r hr).2.2.2
  rw [zero_add] at h
  exact h

#print axioms test_sound
#print axioms run_sound
#print axioms valid
end Winding.Slope.Plane
