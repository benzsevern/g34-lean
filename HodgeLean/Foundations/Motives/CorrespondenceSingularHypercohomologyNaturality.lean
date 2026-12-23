module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularInverseImageAugmentation

@[expose] public section

/-! # The actual singular augmentation square on hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual rational singular augmentation intertwines inverse image on hypercohomology. -/
theorem hypercohomologySingularAugmentation_naturality {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    (n : ℤ) (α : ℍ^n(Y; constantFieldSheafComplexInt ℚ Y)) :
    hypercohomologyInverseImagePullback f (singularComplexInverseImagePullback f) n
        (hypercohomologyMap Y (constantsToSingularCochainComplexInt Y ℚ) n α) =
      hypercohomologyMap X (constantsToSingularCochainComplexInt X ℚ) n
        (hypercohomologyInverseImagePullback f (constantFieldInverseImagePullback ℚ f) n α) :=
  hypercohomologyInverseImagePullback_naturality f
    (constantsToSingularCochainComplexInt Y ℚ) (constantsToSingularCochainComplexInt X ℚ)
    (constantFieldInverseImagePullback ℚ f) (singularComplexInverseImagePullback f)
    (constantsToSingularComplexInt_inverseImage f) n α

end HodgeLean.Foundations.Motives
