import FourthCycles
import FourthTerras

/-!
# One set of four moving-grid jobs for both conclusions

The cycle argument uses the 48-bit descent floor. The finite-path
argument instead uses agreement below 2^64. Primary tests and retries
are obligations on the original decoded integer in both arguments.
-/
namespace Winding.SlopeProducts.Deadline.Quadrupled
open Shift History History.OpenPath History.OpenPath.First
open Slope.Short

variable {L J K V : List Cert.Job} {x t : ℕ}

/-- All fourth-grid jobs cleared within the declared deadline, including
any independently verified tails. This interface allows different lists
of residuals on the four intervals. -/
theorem rows_by_deadline (h97 : Executed97)
    {s₁ s₂ s₃ s₄ : List Tilt.Tail}
    (hv₁ : Tilt.TailsValid s₁) (hd₁ : Tilt.budget s₁ ≤ 4096)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed s₁ d)
    (hv₂ : Tilt.TailsValid s₂) (hd₂ : Tilt.budget s₂ ≤ 4096)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed s₂ d)
    (hv₃ : Tilt.TailsValid s₃) (hd₃ : Tilt.budget s₃ ≤ 4096)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed s₃ d)
    (hv₄ : Tilt.TailsValid s₄) (hd₄ : Tilt.budget s₄ ≤ 4096)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Executed s₄ d) :
    RowsWithin 4096 Eval.head.get Slope.local12 2200000005500016 := by
  have rows₂ := (Translated.both_by h97 hv₁ hd₁ hL heL hv₂ hd₂ hJ heJ).2
  have rows₃ := Tripled.extend rows₂ hv₃ hd₃ hK heK
  exact extend rows₃ hv₄ hd₄ hV heV

/-- The cycle data requires no small-input agreement premise. -/
theorem cycle_data (h97 : Executed97)
    (rows : RowsWithin 4096 Eval.head.get Slope.local12 2200000005500016)
    (floor48 : SmallDescent 48) :
    Slope.Bounded.Data Eval.head.get Slope.local12 2200000005500016 := by
  have hm := (FiniteWindow.mixed_iff _ _ _).mp
    (mixed_by (weaken (closed2048 h97) (by decide : 2048 ≤ 100000)))
  have hr := (rows_iff _ _ _).mp (rows.weaken (by decide) le_rfl)
  exact Slope.Bounded.certified floor48 hm hr

def CycleBounds : Prop :=
  ∀ z n : ℕ, 0 < z → 0 < n → ordinary^[n] z = z → (z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) →
    Fourth.AtFourth (Ordinary.oddVisits z n) n ∧
    (∃ i < n, 3678618867223154031561811338773 < ordinary^[i] z) ∧
    (n ≤ 10^16 → Fourth.ShortList (Ordinary.oddVisits z n) n ∧
      ∀ d : ℕ, 0 < d → d < n → ordinary^[d] z ≠ z)

def FirstBounds : Prop :=
  (∀ x t : ℕ, 1 < x → (t < 2982918458500411 ∨ oddCount x t < 1882012007945416) →
    (CoefficientAt x t ↔ DropAt x t)) ∧
  (∀ x t : ℕ, Failure x t →
    (2365627332311699 * (t:ℤ) - 3749430612395068 * oddCount x t ≤ 1) ∧
    ((oddCount x t = 1882012007945416 ∧ t = 2982918458500411) ∨
      (2365627332311699 ≤ oddCount x t ∧ 3749430612395068 ≤ t)))

theorem cycle_bounds (h97 : Executed97)
    (rows : RowsWithin 4096 Eval.head.get Slope.local12 2200000005500016)
    (floor48 : SmallDescent 48) : CycleBounds := by
  have h := cycle_data h97 rows floor48
  intro z n hz hn hr hne
  exact ⟨Fourth.ordinary_bound h le_rfl hz hn hr hne,
    Fourth.slope_peak h le_rfl hz hn hr hne, Fourth.short_returns h le_rfl hz hn hr hne⟩

theorem first_bounds (h97 : Executed97)
    (rows : RowsWithin 4096 Eval.head.get Slope.local12 2200000005500016)
    (small : Agreement (2^64-1)) : FirstBounds := by
  have scan := fast_mixed h97
  constructor
  · rintro x t hx (ht|hk)
    · exact ResetPrice.Quadruple.agreement scan rows le_rfl small hx ht
    exact ResetPrice.Quadruple.agreement_by_count scan rows le_rfl small hx hk
  intro x t hf
  exact ⟨ResetPrice.Quadruple.determinant scan rows le_rfl small hf,
    ResetPrice.Quadruple.pair scan rows le_rfl small hf⟩

theorem first_descent (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Executed [] d)
    (small : Agreement (2^64-1)) (hx : 1 < x) (ht : t < 2982918458500411) :
    CoefficientAt x t ↔ DropAt x t := by
  obtain ⟨scan,rows⟩ := all4096 h97 hL heL hJ heJ hK heK hV heV
  exact ResetPrice.Quadruple.agreement scan rows le_rfl small hx ht

theorem first_obstruction (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Executed [] d)
    (small : Agreement (2^64-1)) (hf : Failure x t) :
    (2365627332311699 * (t:ℤ) - 3749430612395068 * oddCount x t ≤ 1) ∧
      ((oddCount x t = 1882012007945416 ∧ t = 2982918458500411) ∨
        (2365627332311699 ≤ oddCount x t ∧ 3749430612395068 ≤ t)) := by
  have rows := (all4096 h97 hL heL hJ heJ hK heK hV heV).2
  exact (first_bounds h97 rows small).2 x t hf

/-- One collection of jobs, both numeric bounds. No assumption on the
order of execution or on the minimality of the return. -/
theorem joint (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (hV : Pieces.Adjacent 5500016 (V.map Cert.Job.piece) 550000005500016)
    (heV : ∀ d ∈ V, Executed [] d)
    (floor48 : SmallDescent 48) (small : Agreement (2^64-1)) :
    (∀ z n : ℕ, 0 < z → 0 < n → ordinary^[n] z = z → (z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) →
      ((Ordinary.oddVisits z n = 2365627332311699 ∧ n = 6115057944706767) ∨
        (2849242656677982 ≤ Ordinary.oddVisits z n ∧
          4515942766289725 ≤ n - Ordinary.oddVisits z n ∧ 7365185422967707 ≤ n))) ∧
    (∀ x t : ℕ, 1 < x → t < 2982918458500411 → (CoefficientAt x t ↔ DropAt x t)) := by
  obtain ⟨scan,rows⟩ := all4096 h97 hL heL hJ heJ hK heK hV heV
  have h := cycle_data h97 rows floor48
  exact ⟨fun _ _ hz hn hr hne => Fourth.ordinary_bound h le_rfl hz hn hr hne,
    fun _ _ hx ht => ResetPrice.Quadruple.agreement scan rows le_rfl small hx ht⟩

/-- For the declared 501-piece CUDA schedule, adjacency and lane choices
are fixed. The remaining fourth-grid hypothesis concerns admitted starts. -/
theorem joint_schedule (h97 : Executed97)
    (hL : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (heL : ∀ d ∈ L, Tilt.Executed [] d)
    (hJ : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (heJ : ∀ d ∈ J, Translated.Executed [] d)
    (hK : Pieces.Adjacent 6000017 (K.map Cert.Job.piece) 550000005500016)
    (heK : ∀ d ∈ K, Tripled.Executed [] d)
    (heV : ∀ p < 501, Executed [] (Fourth.job p))
    (floor48 : SmallDescent 48) (small : Agreement (2^64-1)) :
    CycleBounds ∧ FirstBounds := by
  have rows₃ := (Tripled.all4096 h97 hL heL hJ heJ hK heK).2
  have rows := scheduled rows₃ (us := []) (by simp [Tilt.TailsValid]) (by decide) heV
  exact ⟨cycle_bounds h97 rows floor48,first_bounds h97 rows small⟩

#print axioms rows_by_deadline
#print axioms cycle_data
#print axioms cycle_bounds
#print axioms first_bounds
#print axioms first_descent
#print axioms first_obstruction
#print axioms joint
#print axioms joint_schedule
end Winding.SlopeProducts.Deadline.Quadrupled
