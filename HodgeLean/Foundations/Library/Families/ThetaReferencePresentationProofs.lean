module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleCube
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentationGluing

/-! # Normalized factor coordinates for the reference presentation -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.ThetaReferencePresentationProofs

theorem referenceFactorCoordinates_of_thetaPresentation_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (a : b5_V (Fin u.rank → ℤ) u.filtration)
    (e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3))
    {M : X.left.Modules} (P : M.ProjPresentation X.hom n)
    (he : ∀ z, Point.map e.hom (u.cover (z + a)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
    (hP : P.toProj = e.hom.left ≫
      thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b) :
    Nonempty (ReferenceFactorCoordinates X u Q a b P) := by
  obtain ⟨C, hC⟩ := ThetaReferencePresentationGluing.exists_factorCoordinates P he hP
  refine ⟨⟨C, ?_⟩⟩
  intro j z
  obtain ⟨i, hi⟩ := ThetaReferencePresentationGluing.exists_chart_at P he hP z
  let W := ThetaReferencePresentationOverlap.chart P i
  let w : u.domain a W := ⟨z, hi⟩
  obtain ⟨g, hg, hval⟩ := ThetaReferencePresentationOverlap.exists_chart_ratio P he hP i j
  have hz := (ThetaReferencePresentationOverlap.mem_chart_iff P he hP i z).mp hi
  calc
    _ = ThetaReferencePresentationOverlap.scalarValue g ⟨u.cover (z + a), hi⟩ * (b i).val z :=
      hC ⊤ W le_top i le_rfl (analytifyGlobalSection X M (P.σ j)) g hg w
    _ = ((b j).val z / (b i).val z) * (b i).val z :=
      congrArg (· * (b i).val z) (hval w)
    _ = (b j).val z := div_mul_cancel₀ _ hz

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.ThetaReferencePresentationProofs

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.ThetaReferencePresentationProofs.referenceFactorCoordinates_of_thetaPresentation_aux
