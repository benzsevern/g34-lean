module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorBifunctor
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorFunctorAdditive

@[expose] public section

/-! # Additivity in the first tensor factor
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual sectionwise tensor bifunctor is additive in the first factor. -/
instance additiveTensorPresheafBifunctor_additive (C : Type) [Category C] :
    (additiveTensorPresheafBifunctor C).Additive where
  map_add {F F'} f g := by
    apply NatTrans.ext
    funext G
    change additiveTensorPresheafMap (f + g) (𝟙 G) =
      additiveTensorPresheafMap f (𝟙 G) + additiveTensorPresheafMap g (𝟙 G)
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change ((f.app U) a + (g.app U) a) ⊗ₜ[ℤ] b =
      ((f.app U) a) ⊗ₜ[ℤ] b + ((g.app U) a) ⊗ₜ[ℤ] b
    exact TensorProduct.add_tmul _ _ _

end HodgeLean.Foundations.Motives
