module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSheafComplexIsoInt
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPresheafAugmentationSheafification

@[expose] public section

/-! # Actual holomorphic augmentation under the integer constant-complex identification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual presheaf holomorphic augmentation becomes the retained integer constant-to-forms map. -/
theorem constantPresheafSheafComplexIsoInt_holomorphicAugmentation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] :
    HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToHolomorphicDeRhamPresheafComplex X (dim X.left))) ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
      ComplexShape.embeddingUpNat =
    (constantPresheafSheafComplexIsoInt X ℂ).hom ≫ constantsToHolomorphicDeRhamComplexInt X := by
  change HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  exact congrArg (fun f => HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
    (constantsToHolomorphicDeRhamPresheafComplex_sheafification X (dim X.left))

end HodgeLean.Foundations.Motives
