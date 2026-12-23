module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSingularAugmentationInt

@[expose] public section

/-! # The actual constant-presheaf singular augmentation equivalence
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual constant-presheaf augmentation to singular cochains is a quasi-isomorphism. -/
theorem constantPresheafSingularAugmentation_quasiIso (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (R : Type) [Field R] :
    QuasiIso (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat) := by
  rw [constantPresheafSheafComplexIsoInt_singularAugmentation]
  letI := constantsToSingularCochainComplexInt_quasiIso X R
  infer_instance

end HodgeLean.Foundations.Motives
