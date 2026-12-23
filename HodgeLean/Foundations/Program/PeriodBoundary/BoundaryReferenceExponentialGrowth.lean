module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFiniteExponentialBounds

@[expose] public section


/-! # Polynomial growth of reference finite exponentials -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
local notation "EV" => EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))
local notation "MatH" => Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)) →
  Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)) → ℂ

/-- The original matrix coordinates control the reference Euclidean
operator norm, with one constant for all endomorphisms.
Source: Bourbaki, Topological Vector Spaces, ch. I, §2, finite-dimensional
norm comparison; Schmid, Invent. Math. 22 (1973), §8. -/
theorem boundary_reference_operator_matrix_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Module.End ℂ (ℂ ⊗[ℚ] H),
      ‖PeriodDomainGeometryGeo_theta H X‖ ≤ K * ‖d1b_endCoord H X‖ := by
  let L : MatH →L[ℂ] (EV →L[ℂ] EV) :=
    LinearMap.toContinuousLinearMap ((PeriodDomainGeometryGeo_theta H).toLinearMap ∘ₗ
      (d1b_endCoord H).symm.toLinearMap)
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  intro X
  have hLX : L (d1b_endCoord H X) = PeriodDomainGeometryGeo_theta H X := by
    change PeriodDomainGeometryGeo_theta H ((d1b_endCoord H).symm (d1b_endCoord H X)) = _
    rw [LinearEquiv.symm_apply_apply]
  calc
    _ = ‖L (d1b_endCoord H X)‖ := congrArg norm hLX.symm
    _ ≤ ‖L‖ * ‖d1b_endCoord H X‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * ‖d1b_endCoord H X‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

#print axioms boundary_reference_operator_matrix_bound

/-- The finite exponential and its negative-argument counterpart have
polynomial operator norm growth in the reference marking, in every rank.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
Bourbaki, Lie Groups and Lie Algebras, ch. II, §6, no. 1. -/
theorem boundary_reference_expNil_polynomial_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Module.End ℂ (ℂ ⊗[ℚ] H),
      ‖PeriodDomainGeometryGeo_theta H (e1_expNil X)‖ ≤
        C * (1 + ‖PeriodDomainGeometryGeo_theta H X‖) ^ Module.finrank ℂ (ℂ ⊗[ℚ] H) ∧
      ‖PeriodDomainGeometryGeo_theta H (e1_expNil (-X))‖ ≤
        C * (1 + ‖PeriodDomainGeometryGeo_theta H X‖) ^ Module.finrank ℂ (ℂ ⊗[ℚ] H) := by
  let d := Module.finrank ℂ (ℂ ⊗[ℚ] H)
  let C : ℝ := (∑ j ∈ Finset.range d, ‖((j.factorial : ℂ)⁻¹)‖) *
    max ‖(1 : EV →L[ℂ] EV)‖ 1
  have hC : 0 ≤ C := mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    ((norm_nonneg _).trans (le_max_left _ _))
  have hb (X : Module.End ℂ (ℂ ⊗[ℚ] H)) :
      ‖PeriodDomainGeometryGeo_theta H (e1_expNil X)‖ ≤
        (C + 1) * (1 + ‖PeriodDomainGeometryGeo_theta H X‖) ^ d := by
    rw [PeriodDomainGeometryGeo_theta_expNil]
    exact (boundary_finite_polynomial_norm_bound d (fun j ↦ (j.factorial : ℂ)⁻¹)
      (PeriodDomainGeometryGeo_theta H X)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  refine ⟨C + 1, by linarith, fun X ↦ ⟨hb X, ?_⟩⟩
  simpa only [map_neg, norm_neg] using hb (-X)

#print axioms boundary_reference_expNil_polynomial_bound

/-- The simultaneous finite exponential and its negative have polynomial
operator norm growth in the absolute values of their coefficients. No
commutativity assumption is needed for this polynomial norm estimate.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27), finite
exponential polynomial growth. -/
theorem boundary_reference_expNil_sum_growth {n : ℕ}
    (N : Fin n → Module.End ℂ (ℂ ⊗[ℚ] H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin n → ℂ,
      ‖PeriodDomainGeometryGeo_theta H (e1_expNil (∑ i, z i • N i))‖ ≤
        C * (1 + ∑ i, ‖z i‖) ^ Module.finrank ℂ (ℂ ⊗[ℚ] H) ∧
      ‖PeriodDomainGeometryGeo_theta H (e1_expNil (-(∑ i, z i • N i)))‖ ≤
        C * (1 + ∑ i, ‖z i‖) ^ Module.finrank ℂ (ℂ ⊗[ℚ] H) := by
  classical
  obtain ⟨C₀, hC₀, hb⟩ := boundary_reference_expNil_polynomial_bound (H := H)
  let d := Module.finrank ℂ (ℂ ⊗[ℚ] H)
  let A : ℝ := (∑ i, ‖PeriodDomainGeometryGeo_theta H (N i)‖) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hNi (i : Fin n) : ‖PeriodDomainGeometryGeo_theta H (N i)‖ ≤ A := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j ↦ ‖PeriodDomainGeometryGeo_theta H (N j)‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp [A]
    linarith
  refine ⟨C₀ * (1 + A) ^ d, by positivity, ?_⟩
  intro z
  let S : ℝ := ∑ i, ‖z i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum : ‖PeriodDomainGeometryGeo_theta H (∑ i, z i • N i)‖ ≤ A * S := by
    calc
      _ = ‖∑ i, z i • PeriodDomainGeometryGeo_theta H (N i)‖ := by
        simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖z i • PeriodDomainGeometryGeo_theta H (N i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, A * ‖z i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hNi i) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = _ := by rw [← Finset.mul_sum]
  have hbase : 1 + ‖PeriodDomainGeometryGeo_theta H (∑ i, z i • N i)‖ ≤
      (1 + A) * (1 + S) := by nlinarith
  have hbound : C₀ * (1 + ‖PeriodDomainGeometryGeo_theta H (∑ i, z i • N i)‖) ^ d ≤
      (C₀ * (1 + A) ^ d) * (1 + S) ^ d := by
    calc
      _ ≤ C₀ * ((1 + A) * (1 + S)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) hC₀.le
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨h₁, h₂⟩ := hb (∑ i, z i • N i)
  exact ⟨h₁.trans hbound, h₂.trans hbound⟩

#print axioms boundary_reference_expNil_sum_growth
end HodgeLean.Foundations.Program
