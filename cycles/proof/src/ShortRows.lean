import BoundedBlock
import FiniteReturn

/-! The original tilted grid with an explicit deadline on each retained start. -/
namespace Winding.Slope.Short
open History History.OpenPath History.OpenPath.FiniteWindow Shift

def RowsWithin (D : ℕ) (F T : Table) (N : ℕ) : Prop :=
  ∀ t < N, ∃ u < 2^128, Mantissa denom.toNat (row t) u ∧
    ∀ b, 47 ≤ b → b < 101 →
      (∃ L n, 12 ≤ L ∧ L ≤ 24 ∧ 2 ≤ n ∧ n ≤ 10 ∧
        (Pass (sample u b) L n → Clears D (sample u b))) ∨
      (∃ n, 2 ≤ n ∧ n ≤ 10 ∧
        (HistoryPass F (sample u b) 16 n → Clears D (sample u b))) ∨
      (∃ n, 2 ≤ n ∧ n ≤ 10 ∧
        (LocalPass F T (sample u b) n → Clears D (sample u b)))

theorem rows_iff (F T : Table) (N : ℕ) :
    RowsWithin 100000 F T N ↔ Bounded.Rows F T N := Iff.rfl

theorem RowsWithin.weaken {D E N M : ℕ} {F T : Table} (h : RowsWithin D F T N)
    (hd : D ≤ E) (hm : M ≤ N) : RowsWithin E F T M := by
  have lift (m : ℕ) (hc : Clears D m) : Clears E m := by
    obtain ⟨t,ht,hs⟩ := hc
    exact ⟨t,ht.trans hd,hs⟩
  intro t ht
  obtain ⟨u,hu,hr,hc⟩ := h t (ht.trans_le hm)
  refine ⟨u,hu,hr,?_⟩
  intro b hb hb'
  rcases hc b hb hb' with ⟨L,n,hL,hL',hn,hn',ha⟩ | ⟨n,hn,hn',ha⟩ | ⟨n,hn,hn',ha⟩
  · exact Or.inl ⟨L,n,hL,hL',hn,hn',fun hh => lift _ (ha hh)⟩
  · exact Or.inr (Or.inl ⟨n,hn,hn',fun hh => lift _ (ha hh)⟩)
  exact Or.inr (Or.inr ⟨n,hn,hn',fun hh => lift _ (ha hh)⟩)

def Below (x : ℕ) (S : ℤ) (i y d : ℕ) : Prop :=
  Path 16 (shortcut^[i] x) y d ∧
    score (hgt denom) slope denom y d < S + slope * oddCount x i - denom * i

def Contact (x : ℕ) (S : ℤ) (i : ℕ) : Prop := ∃ y d, Below x S i y d

#print axioms rows_iff
#print axioms RowsWithin.weaken
end Winding.Slope.Short
