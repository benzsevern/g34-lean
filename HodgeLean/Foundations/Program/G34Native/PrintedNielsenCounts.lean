module

public import HodgeLean.Foundations.Program.G34Native.PrintedPairedSelector
public import HodgeLean.Foundations.Program.G34Native.PrintedCoverFamily

@[expose] public section

/-! # The representation-level Chevalley–Weil sums on the printed Nielsen component -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The original reflection representation is nontrivial, detected by its central scalar word.
Source: G34 Appendix A; the nonreal central cubic scalar. -/
theorem printedRepresentation_nontrivial :
    ∃ g v, printedRepresentation g v ≠ v := by
  refine ⟨printedQuadraticScalar, fun _ ↦ 1, ?_⟩
  intro h
  rw [printedRepresentation_scalar] at h
  have hv := congrFun h 0
  have hw : skelg34_omega = 1 := by simpa using hv
  exact printedOmega_ne_conjugate (by rw [hw]; simp)

/-- Matrix rank equals the rank of the same representation operator.
Source: the matrix representation of a linear operator; G34 Proposition 3.1. -/
theorem printedRepresentation_rank (g : PrintedReflectionGroup) :
    Module.finrank ℂ (LinearMap.range (printedRepresentation g - LinearMap.id)) =
      (printedMatrix g - 1).rank := by
  have he : printedRepresentation g - LinearMap.id = Matrix.toLin' (printedMatrix g - 1) := by
    change Matrix.toLin' (printedMatrix g) - LinearMap.id = _
    rw [map_sub, Matrix.toLin'_one]
  exact congrArg (fun f : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) ↦
    Module.finrank ℂ (LinearMap.range f)) he

/-- The age is computed from exactly the same matrix characteristic polynomial.
Source: G34 Proposition 3.1 and the definition of age. -/
theorem printedRepresentation_age (g : PrintedReflectionGroup) :
    b4_age (printedRepresentation g) = g34h_age (printedMatrix g) := by
  change (Multiset.map g32h_angle (Matrix.toLin' (printedMatrix g)).charpoly.roots).sum = _
  rw [Matrix.charpoly_toLin']
  rfl

/-- Every matrix in a printed Nielsen tuple is an involution.
Source: G34 Appendix A and the prescribed reflection conjugacy classes. -/
theorem printedNielsen_matrix_sq (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i ↦ printedMatrix (g i))) (i : Fin 20) :
    printedMatrix (g i) * printedMatrix (g i) = 1 := by
  obtain ⟨k, _, k', _, hk, hi⟩ := hg.1 i
  have hk' : k' * k = 1 := mul_eq_one_comm.mp hk
  change printedMatrix (g i) = k * g34h_refl skelg34_omega 0 * k' at hi
  rw [hi]
  change (k * g34h_refl skelg34_omega 0 * k') *
    (k * g34h_refl skelg34_omega 0 * k') = 1
  calc
    _ = k * (g34h_refl skelg34_omega 0 * (k' * k) * g34h_refl skelg34_omega 0) * k' := by
      noncomm_ring
    _ = 1 := by rw [hk', mul_one, g34h_refl_sq _ g34h_omega_sq_add, mul_one, hk]

/-- The sum of topological rank contributions is 20, rather than the multiplicity 8.
Source: G34 Proposition 3.1; `g34h_multCW_of_nielsen`. -/
theorem printedNielsen_rank_sum (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i ↦ printedMatrix (g i))) :
    (∑ i, (Module.finrank ℂ (LinearMap.range (printedRepresentation (g i) - LinearMap.id)) : ℝ)) = 20 := by
  have hi := g34h_multCW_of_nielsen (fun i ↦ printedMatrix (g i)) hg
  unfold g34h_multCW at hi
  dsimp only at hi
  norm_num only [Nat.cast_ofNat, Int.reduceMul] at hi
  have hs : (∑ i, ((printedMatrix (g i) - 1).rank : ℤ)) = 20 := by linarith
  simp only [printedRepresentation_rank]
  exact_mod_cast hs

/-- Positive local rotations have the same age sum as their inverses here, since each is a
reflection; the holomorphic sum is 10, before subtracting the degree six.
Source: G34 Proposition 3.1; `g34h_holoCW_of_nielsen`. -/
theorem printedNielsen_age_sum (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i ↦ printedMatrix (g i))) :
    (∑ i, b4_age (printedRepresentation (g i))) = 10 := by
  have hi := g34h_holoCW_of_nielsen (fun i ↦ printedMatrix (g i)) hg
  have hinv (i : Fin 20) : (printedMatrix (g i))⁻¹ = printedMatrix (g i) :=
    Matrix.inv_eq_left_inv (printedNielsen_matrix_sq g hg i)
  simp only [g34h_holoCW, hinv, Nat.cast_ofNat] at hi
  simp only [printedRepresentation_age]
  linarith

/-- The conjugate reflection constituent has the same holomorphic age sum.
Source: Chevalley–Weil; Serre, §6; `HurwitzPrymRex_age_add_bar`. -/
theorem printedNielsen_bar_age_sum (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i ↦ printedMatrix (g i))) :
    (∑ i, b4_age (HurwitzPrymRex_barRep printedRepresentation (g i))) = 10 := by
  have hs : (∑ i, b4_age (HurwitzPrymRex_barRep printedRepresentation (g i))) +
      (∑ i, b4_age (printedRepresentation (g i))) = 20 := by
    rw [← Finset.sum_add_distrib, ← printedNielsen_rank_sum g hg]
    exact Finset.sum_congr rfl fun i _ ↦ HurwitzPrymRex_age_add_bar printedRepresentation (g i)
  rw [printedNielsen_age_sum g hg] at hs
  linarith

#print axioms printedRepresentation_nontrivial
#print axioms printedRepresentation_rank
#print axioms printedRepresentation_age
#print axioms printedNielsen_matrix_sq
#print axioms printedNielsen_rank_sum
#print axioms printedNielsen_age_sum
#print axioms printedNielsen_bar_age_sum
end HodgeLean.Foundations.Program.G34Native
