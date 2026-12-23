module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationIso

@[expose] public section

/-! # Actual multiplication with functorial sheafification of its tensor source
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Actual multiplication from the functorially sheafified tensor complex into the original complex. -/
def holomorphicDeRhamSheafificationProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamTensorPresheafComplex X d) ⟶ holomorphicDeRhamComplex X d :=
  (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
      (holomorphicDeRhamPresheafComplexProduct X d) ≫
    (holomorphicDeRhamSheafificationIso X d).hom

end HodgeLean.Foundations.Motives
