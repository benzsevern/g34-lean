module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProductEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductDifferential

@[expose] public section

/-! # The signed product identity as a presheaf morphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The actual tensor presheaf multiplication obeys the signed differential identity. -/
theorem holomorphicDeRhamPresheafProduct_differential (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    holomorphicDeRhamPresheafProductOf X d (rfl : p + q = p + q) ≫
        holomorphicDeRhamDifferential X d (p + q) =
      ((-1 : ℤˣ) ^ p) •
        (additiveTensorPresheafMap (𝟙 (holomorphicDeRhamPresheaf X d p))
          (holomorphicDeRhamDifferential X d q) ≫
          holomorphicDeRhamPresheafProductOf X d (by omega : p + (q + 1) = p + q + 1)) +
      (additiveTensorPresheafMap (holomorphicDeRhamDifferential X d p)
          (𝟙 (holomorphicDeRhamPresheaf X d q)) ≫
          holomorphicDeRhamPresheafProductOf X d (by omega : (p + 1) + q = p + q + 1)) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change holomorphicFormDifferential X d U (p + q) (holomorphicFormProduct X d U p q a b) =
    ((-1 : ℤˣ) ^ p) • holomorphicFormProductOf X d U (by omega : p + (q + 1) = p + q + 1)
      a (holomorphicFormDifferential X d U q b) +
    holomorphicFormProductOf X d U (by omega : (p + 1) + q = p + q + 1)
      (holomorphicFormDifferential X d U p a) b
  exact holomorphicFormProduct_differential X d U p q a b

end HodgeLean.Foundations.Motives
