module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafSheafComplexIsoInt
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafAugmentationSheafification
public import HodgeLean.Foundations.ComplexSheafSingularDefs

@[expose] public section

/-! # Actual singular augmentation under the integer constant-complex identification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual presheaf augmentation becomes the retained integer constant-to-singular map. -/
theorem constantPresheafSheafComplexIsoInt_singularAugmentation (X : Over (Spec ↧ℂ))
    (R : Type) [Field R] :
    HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat =
    (constantPresheafSheafComplexIsoInt X R).hom ≫ constantsToSingularCochainComplexInt X R := by
  let Y := TopCat.of (ComplexPoint X)
  change HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap
      ((HomologicalComplex.singleMapHomologicalComplex
        (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat) (.up ℕ) 0).hom.app
        (TopCat.Presheaf.const Y (AddCommGrpCat.of R))) ComplexShape.embeddingUpNat ≫
    HomologicalComplex.extendMap (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex R Y)
      ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp]
  exact congrArg (fun f => HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
    (constantsToSingularCochainPresheafComplex_sheafification R Y)

end HodgeLean.Foundations.Motives
