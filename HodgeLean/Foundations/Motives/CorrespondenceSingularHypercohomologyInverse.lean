module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularHypercohomologyNaturality
public import HodgeLean.Foundations.ComplexSheafSingular

@[expose] public section

/-! # Naturality of the actual inverse singular augmentation equivalence
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The inverse of the actual constant-to-singular hypercohomology equivalence commutes with inverse image. -/
theorem fieldHypercohomologySingular_symm_inverseImage {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (n : ℤ) (β : ℍ^n(Y; singularCochainSheafComplexInt Y ℚ)) :
    (fieldHypercohomologySingularCochainAddEquiv ℚ X n).symm
        (hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) n β) =
      hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) n
        ((fieldHypercohomologySingularCochainAddEquiv ℚ Y n).symm β) := by
  apply (fieldHypercohomologySingularCochainAddEquiv ℚ X n).injective
  rw [AddEquiv.apply_symm_apply]
  change hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) n β =
    hypercohomologyMap X (constantsToSingularCochainComplexInt X ℚ) n
      (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) n
        ((fieldHypercohomologySingularCochainAddEquiv ℚ Y n).symm β))
  rw [← hypercohomologySingularAugmentation_naturality]
  change hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) n β =
    hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) n
      ((fieldHypercohomologySingularCochainAddEquiv ℚ Y n)
        ((fieldHypercohomologySingularCochainAddEquiv ℚ Y n).symm β))
  rw [AddEquiv.apply_symm_apply]

end HodgeLean.Foundations.Motives
