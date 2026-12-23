module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorHomExt
public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPresheafAugmentation
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexInclusionNaturality

@[expose] public section

/-! # Multiplicativity of the actual holomorphic presheaf augmentation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual holomorphic constant augmentation is multiplicative as a map of the original presheaf complexes. -/
theorem constantsToHolomorphicDeRhamPresheafComplex_product
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
        (constantsToHolomorphicDeRhamPresheafComplex X d)
        (constantsToHolomorphicDeRhamPresheafComplex X d) ≫ holomorphicDeRhamPresheafComplexProduct X d =
    constantPresheafComplexProduct ℂ (TopCat.of (ComplexPoint X)) ≫
      constantsToHolomorphicDeRhamPresheafComplex X d := by
  apply constantPresheafTensor_hom_ext (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ) (AddCommGrpCat.of ℂ)
  simp only [HomologicalComplex.comp_f, holomorphicDeRhamPresheafComplexProduct]
  rw [← Category.assoc, additiveTensorPresheafComplexInclusion_naturality,
    Category.assoc]
  change additiveTensorPresheafMap ((constantsToHolomorphicDeRhamPresheafComplex X d).f 0)
      ((constantsToHolomorphicDeRhamPresheafComplex X d).f 0) ≫
      (holomorphicDeRhamTensorInclusion X d 0 0 0 rfl ≫ holomorphicDeRhamComplexProductComponent X d 0) =
    additiveTensorPresheafComplexInclusion (TopCat.of (ComplexPoint X))
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ)) 0 0 0 rfl ≫
      ((constantPresheafComplexProduct ℂ (TopCat.of (ComplexPoint X))).f 0 ≫
        (constantsToHolomorphicDeRhamPresheafComplex X d).f 0)
  rw [holomorphicDeRhamComplexProductComponent_summand X d 0 0 0 rfl]
  rw [← Category.assoc, constantPresheafComplexProduct_summand]
  simp only [constantsToHolomorphicDeRhamPresheafComplex,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact constantsToHolomorphicDeRhamZero_product X d

end HodgeLean.Foundations.Motives
