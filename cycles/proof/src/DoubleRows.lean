import DoubleFactors

/-!
# The translated mantissa at the physical row

The table uses local indices z. The row it encloses has original index
z + 550000000000000. The old grid supplies the overlap, so a new job
list starts at local index 6000017. The integer descent checks stay explicit.
-/
namespace Winding.SlopeProducts.Double
open Shift History History.OpenPath Slope.Bounded

/-- The signed offset of sixteen is already included in B₀. -/
theorem physical_row (z : ℕ) : Slope.row (z + shift) = (A*z+B₁)%R := by
  rw [signed_row,phase_shift,Nat.add_mod_mod,Nat.mul_add,Nat.add_assoc,Nat.add_comm (A*shift)]

theorem digits (z : ℕ) :
    (low (z%W) + (mid (z/W%W) + high (z/(W*W))))%R = Slope.row (z + shift) := by
  have hz : z = z%W + (W*(z/W%W) + W*W*(z/(W*W))) := by
    unfold W
    omega
  rw [physical_row,low,mid,high]
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,← Nat.add_mod,Nat.add_mod_mod]
  congr 1
  conv_rhs => rw [hz]
  ring

/-- Normalization needs a positive final residue throughout the second grid. -/
theorem nonzero {z : ℕ} (hz : z < Slope.count) : 0 < Slope.row (z + shift) := by
  rw [physical_row]
  by_contra! hn
  have h0 : (A*z+B₁)%R = 0 := by omega
  have hm : shift ∣ R := ⟨431166034846567,by decide⟩
  have h₁ : (A*z+B₁)%shift = 0 := by rw [← Nat.mod_mod_of_dvd _ hm,h0,Nat.zero_mod]
  have h₂ : (A*z+B₁+z)%shift = 5500016 := by
    have he : A*z+B₁+z = B₁ + shift*(683381996816440*z) := by
      unfold shift A
      ring
    rw [he,Nat.add_mul_mod_self_left]
    decide
  have h₃ : z%shift = 5500016 := by
    rw [Nat.add_mod,h₁,zero_add,Nat.mod_mod] at h₂
    exact h₂
  have hcases : z = 5500016 ∨ z = 550000005500016 := by
    unfold shift at h₃
    unfold Slope.count at hz
    omega
  rcases hcases with rfl | rfl <;> norm_num [A,B₁,R] at h0

theorem concrete_row {z : ℕ} (hz : z < Slope.count) :
    upper table z < 2^128 ∧
    Mantissa Slope.denom.toNat (Slope.row (z + shift)) (upper table z) := by
  have hi := Nat.mod_lt z (by decide : 0 < W)
  have hj := Nat.mod_lt (z/W) (by decide : 0 < W)
  have hk : z/(W*W) < 2*W := by
    unfold Slope.count at hz
    unfold W
    omega
  have hr := nonzero hz
  rw [← digits] at hr
  have hu := normalized (by decide : R ≤ 2^100)
    (show low (z%W) < R from Nat.mod_lt _ (by decide))
    (show mid (z/W%W) < R from Nat.mod_lt _ (by decide))
    (show high (z/(W*W)) < R from Nat.mod_lt _ (by decide))
    hr (factors.1 _ hi) (factors.2.1 _ hj) (factors.2.2 _ hk)
  rw [← denom_eq,← digits]
  exact hu.2.2

/-- Bounds and transport are local to the translated device. -/
def returned (d : Cert.Job) : Prop :=
  d.hi ≤ Slope.count ∧ Continuation.Returns table d.via d.lo d.hi

variable {L J : List Cert.Job} {N : ℕ}

/-- Mix transports by row. The translated grid starts at the exact end
of the first grid in physical coordinates. -/
theorem extended_rows (h₀ : Rows Eval.head.get Slope.local12 Slope.count)
    (ha : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (he : ∀ q ∈ J, returned q) :
    Rows Eval.head.get Slope.local12 (shift + N) := by
  intro t ht
  by_cases hold : t < Slope.count
  · exact h₀ t hold
  let z := t - shift
  have hs : Slope.count = shift + 6000017 := by decide
  have hz : z + shift = t := by unfold z; omega
  have hl : 6000017 ≤ z := by omega
  have hu : z < N := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := Pieces.covered ha hl hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.lo ≤ z at hlo
  change z < q.hi at hhi
  obtain ⟨hlim,hret⟩ := he q hq
  obtain ⟨hf,hm⟩ := concrete_row (hhi.trans_le hlim)
  rw [hz] at hm
  refine ⟨upper table z,hf,hm,?_⟩
  intro b hb hb'
  right
  right
  refine ⟨10,by decide,le_rfl,?_⟩
  intro pass
  have hp := (Continuation.accepted_iff (q.via z) hf hb hb').mpr pass
  obtain ⟨j,hj,hc⟩ := hret z hlo hhi (100-b) (by omega) hp
  rw [Continuation.source_eq hb hb'] at hc
  exact ⟨j,hj,hc⟩

/-- Jobs on both devices suffice without a separate mantissa assumption. -/
theorem extended_data (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (hr : ∀ d ∈ L, d.returned)
    (ha : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) N)
    (he : ∀ q ∈ J, returned q) :
    Data Eval.head.get Slope.local12 (shift + N) :=
  certified hs hm (extended_rows (Cert.finite_data hs hm h hr).rows ha he)

theorem full_data (hs : SmallDescent 48) (hm : Mixed 97 Q Eval.head.get)
    (h : Pieces.Adjacent 0 (L.map Cert.Job.piece) Slope.count)
    (hr : ∀ d ∈ L, d.returned)
    (ha : Pieces.Adjacent 6000017 (J.map Cert.Job.piece) Slope.count)
    (he : ∀ q ∈ J, returned q) :
    Data Eval.head.get Slope.local12 1100000006000017 :=
  extended_data hs hm h hr ha he

#print axioms physical_row
#print axioms digits
#print axioms nonzero
#print axioms concrete_row
#print axioms extended_rows
#print axioms extended_data
#print axioms full_data
end Winding.SlopeProducts.Double
