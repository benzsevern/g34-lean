module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicConstantProduct
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProductEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # Multiplicativity of the actual holomorphic zero augmentation on presheaves
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The actual constant-to-holomorphic zero augmentation preserves the actual tensor presheaf multiplication. -/
theorem constantsToHolomorphicDeRhamZero_product (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    additiveTensorPresheafMap (constantsToHolomorphicDeRhamZero X d)
        (constantsToHolomorphicDeRhamZero X d) ≫
      holomorphicDeRhamPresheafProductOf X d (rfl : 0 + 0 = 0) =
    constantAdditivePresheafProduct ℂ (TopCat.of (ComplexPoint X)) ≫ constantsToHolomorphicDeRhamZero X d := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change ℂ at a b
  change holomorphicFormProduct X d U 0 0 (holomorphicFormOfConstant X d U a)
    (holomorphicFormOfConstant X d U b) = holomorphicFormOfConstant X d U (a * b)
  exact holomorphicFormProduct_constants X d U a b

end HodgeLean.Foundations.Motives
