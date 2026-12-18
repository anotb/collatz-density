import HistoryPeriod

/-!
# Executable verification of a packed row certificate

The recurrence updates all prefix data in one pass. Its proof identifies
the result with the definitions used by the scan theorem. Each packed
row holds one threshold byte and 19 bits of witness data. If the
conventional test already excludes the digit, the witness is unused.
-/
namespace Winding.History.Eval
open Shift

structure Frame where
  x : ℕ
  odds : ℕ
  c : ℕ
  cutoff : ℕ

def bound (j p c : ℕ) : ℕ :=
  let s := 3*p + 2*c - 3*2^j
  if s = 0 then 0 else (8192*s+p)/(256*p)+1

def step (j : ℕ) (w : Frame) : Frame :=
  let d := w.x%2
  let odds := w.odds + d
  let c := 3^d*w.c + d*2^j
  ⟨shortcut w.x, odds, c, min w.cutoff (bound (j+1) (3^odds) c)⟩

def frame (z : ℕ) : ℕ → Frame
  | 0 => ⟨z,0,0,54⟩
  | j+1 => step j (frame z j)

theorem frame_eq (z j : ℕ) :
    frame z j = ⟨shortcut^[j] z, oddCount z j, offset z j, firstTable z j⟩ := by
  induction j with
  | zero => simp [frame,offset,firstTable]
  | succ j ih =>
    rw [frame,ih,Function.iterate_succ_apply',firstTable,oddCount_succ,offset]
    unfold limit slack coeff
    rw [oddCount_succ,offset]
    rfl

def trace (n : ℕ) : Trace :=
  ⟨n / 16384 % 16, n % 16384, 1 + n / 262144 % 2⟩

def test (i data : ℕ) : Bool :=
  let f := data%256
  let x := frame (4*i+3) 16
  if x.cutoff ≤ f then true else
    let a := trace (data/256)
    let y := frame a.bits a.len
    let p := 3^y.odds
    let scale := 2^(16-a.len)
    decide (a.len ≤ 16) && decide (a.bits < 2^a.len) &&
    decide (1 ≤ a.trit) && decide (a.trit ≤ 2) &&
    decide (y.odds < x.odds) &&
    decide (x.c % (3*p) = (scale*(p*a.trit+y.c)) % (3*p)) &&
    decide (2*(3^x.odds * initial f + 2048*x.c) < 2048*(scale*(2*y.c+3*p)))

def Sound (i f : ℕ) : Prop :=
  firstTable (4*i+3) 16 ≤ f ∨ ∃ a, Reject 16 (4*i+3) f a

theorem test_sound {i data : ℕ} (h : test i data = true) : Sound i (data%256) := by
  unfold test at h
  simp only [frame_eq] at h
  split at h
  · exact Or.inl (by assumption)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hs,hb⟩,hm⟩,hm'⟩,ho⟩,he⟩,hp⟩ := h
    exact Or.inr ⟨trace (data/256),⟨hs,hb,hm,hm',ho,he⟩,hp⟩

def radix : ℕ := 134217728

def run (base data : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => test base data && run (base+1) (data/radix) n

theorem run_sound {base data n : ℕ} (h : run base data n = true) :
    ∀ j < n, Sound (base+j) (data / radix^j % 256) := by
  induction n generalizing base data with
  | zero => intro j hj; omega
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
  ok : ∀ j < n, Sound (base+j) (get j)

def page (base n data : ℕ) (proof : run base data n = true) : Checked base n :=
  ⟨fun j => data / radix^j % 256, run_sound proof⟩

def join {base n m : ℕ} (a : Checked base n) (b : Checked (base+n) m) :
    Checked base (n+m) where
  get j := if j < n then a.get j else b.get (j-n)
  ok j hj := by
    split
    · exact a.ok j (by assumption)
    · rw [show base+j = base+n+(j-n) by omega]
      exact b.ok _ (by omega)

theorem valid (x : Checked 0 16384) : Valid 16 x.get := by
  intro i hi
  have h := x.ok i hi
  rw [zero_add] at h
  exact h

#print axioms frame_eq
#print axioms test_sound
#print axioms run_sound
#print axioms valid
end Winding.History.Eval
