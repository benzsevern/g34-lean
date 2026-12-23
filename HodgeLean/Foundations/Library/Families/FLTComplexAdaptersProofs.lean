module
-- shake: keep-all

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization
public import HodgeLean.Adapters.DegreeOneLatticeDefs
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import HodgeLean.Foundations.Library.BaseChange.ProjectiveComparisonSpecialization
import HodgeLean.Foundations.Library.Analytic.AnalytificationChowProjective
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso
import all HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization

public section

/-! # Adapters for complex FLT polarised abelian schemes: proofs

Bodies of the statements of `FLTComplexAdapters`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped TensorProduct CategoryTheory.MonObj
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.FLTComplexAdaptersProofs

theorem isIntegral_left_aux {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsIntegral (Over.mk Y.f).left := by
  have : GeometricallyIntegral Y.f := Y.bundle.geometricallyIntegral_of_ring
  exact GeometricallyIntegral.isIntegral_of_subsingleton Y.f

theorem isProjective_hom_aux {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsProjective (Over.mk Y.f).hom := by
  obtain ⟨N, 𝔓, h𝔓⟩ := Y.pol_veryAmple
  have := ProjSpace.coordinate_projection_isProjective ℂ N
  have h := Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion 𝔓.toProj
    (ProjSpace.π ℂ N)
  rw [𝔓.toProj_π] at h
  exact h

theorem isAmpleBySections_pol_aux {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    IsAmpleBySections Y.pol Y.f := by
  obtain ⟨N, 𝔓, h𝔓⟩ := Y.pol_veryAmple
  obtain ⟨𝔓', hto, -⟩ := 𝔓.exists_of_iso (Scheme.Modules.tensorPowOneIso Y.pol).symm
  refine ⟨1, one_pos, N, 𝔓', ?_⟩
  rw [hto]
  exact h𝔓

theorem markedUniformization_cover_aux (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ c : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration
        ≃L[ℂ] (Fin (dim X.left) → ℂ),
      (∀ z, (markedUniformization X).cover z =
        Additive.toMul (complexExponential X (dim X.left) (c z))) ∧
      ∀ l, c (b5_lattice _ (markedUniformization X).filtration l) ∈ abelianPeriodLattice X := by
  let d := dim X.left
  let Λ := b2_abelianLattice X
  let marking : (Fin (2 * d) → ℤ) ≃ₗ[ℤ] Λ := (complexExponentialLatticeBasis X d).equivFun.symm
  let eval := (b2_abelianEval X).comp (marking.toLinearMap.baseChange ℂ)
  let F := LinearMap.ker eval
  have hsurj : Function.Surjective eval :=
    (b2a_eval_surjective X).comp (marking.baseChange ℤ ℂ).surjective
  let evalQuotient := eval.quotKerEquivOfSurjective hsurj
  let coordinates : b5_V (Fin (2 * d) → ℤ) F ≃L[ℂ] (Fin d → ℂ) :=
    ((b2_coord _).symm.trans evalQuotient).toContinuousLinearEquiv
  refine ⟨coordinates, fun z ↦ rfl, fun l ↦ ?_⟩
  have hperiod : coordinates (b5_lattice (Fin (2 * d) → ℤ) F l) = (marking l : Fin d → ℂ) := by
    change evalQuotient ((b2_coord _).symm ((b2_coord _) (F.mkQ (1 ⊗ₜ[ℤ] l)))) = _
    rw [LinearEquiv.symm_apply_apply]
    change b2_abelianEval X ((1 : ℂ) ⊗ₜ[ℤ] marking l) = _
    rw [b2a_eval_tmul, one_smul]
  change coordinates (b5_lattice (Fin (2 * d) → ℤ) F l) ∈ abelianPeriodLattice X
  rw [hperiod]
  exact (marking l).2

end HodgeLean.Foundations.Library.Families.FLTComplexAdaptersProofs
