module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPresheafScalar
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # Complex scalars and actual holomorphic tensor multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
attribute [local instance] chartFieldModule chartFieldTower

/-- A scalar in the first tensor factor passes through the actual form product. -/
theorem holomorphicDeRhamPresheafProductOf_scalar_left
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    {p q k : ℕ} (h : p + q = k) (c : ℂ) :
    additiveTensorPresheafMap (scalarHolomorphicDeRhamPresheaf X d p c)
        (𝟙 (holomorphicDeRhamPresheaf X d q)) ≫
      holomorphicDeRhamPresheafProductOf X d h =
    holomorphicDeRhamPresheafProductOf X d h ≫
      scalarHolomorphicDeRhamPresheaf X d k c := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change HolomorphicForm X d U p at a
  change HolomorphicForm X d U q at b
  change holomorphicFormProductOf X d U h (c • a) b =
    c • holomorphicFormProductOf X d U h a b
  exact LinearMap.congr_fun ((holomorphicFormProductOf X d U h).map_smul c a) b

/-- A scalar in the second tensor factor passes through the actual form product. -/
theorem holomorphicDeRhamPresheafProductOf_scalar_right
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    {p q k : ℕ} (h : p + q = k) (c : ℂ) :
    additiveTensorPresheafMap (𝟙 (holomorphicDeRhamPresheaf X d p))
        (scalarHolomorphicDeRhamPresheaf X d q c) ≫
      holomorphicDeRhamPresheafProductOf X d h =
    holomorphicDeRhamPresheafProductOf X d h ≫
      scalarHolomorphicDeRhamPresheaf X d k c := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change HolomorphicForm X d U p at a
  change HolomorphicForm X d U q at b
  change holomorphicFormProductOf X d U h a (c • b) =
    c • holomorphicFormProductOf X d U h a b
  exact (holomorphicFormProductOf X d U h a).map_smul c b

end HodgeLean.Foundations.Motives
