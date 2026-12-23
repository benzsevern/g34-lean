module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSheafComplexIsoInt
public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientSheafification
public import HodgeLean.Foundations.Motives.CorrespondenceRationalCoefficientSheafification

@[expose] public section

/-! # Actual rational coefficients under the integer constant-complex identification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual rational coefficient map becomes the retained integer map of constant sheaves. -/
theorem constantPresheafSheafComplexIsoInt_rationalCoefficient (X : Over (Spec ↧ℂ)) :
    HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantAdditivePresheafComplexMap (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat ≫ (constantPresheafSheafComplexIsoInt X ℂ).hom =
    (constantPresheafSheafComplexIsoInt X ℚ).hom ≫ fieldToComplexConstantSheafComplexInt ℚ X := by
  let Y := TopCat.of (ComplexPoint X)
  change HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  exact congrArg (fun f => HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
    (constantAdditivePresheafComplexMap_sheafification (algebraMap ℚ ℂ) Y)

end HodgeLean.Foundations.Motives
