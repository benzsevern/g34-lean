module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientMap
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # Multiplicativity of actual constant coefficient maps
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Actual coefficient maps of constant presheaves preserve their actual multiplication. -/
theorem constantAdditivePresheafMap_product {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    additiveTensorPresheafMap (constantAdditivePresheafMap φ Y) (constantAdditivePresheafMap φ Y) ≫
        constantAdditivePresheafProduct S Y =
      constantAdditivePresheafProduct R Y ≫ constantAdditivePresheafMap φ Y := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change R at a b
  change φ a * φ b = φ (a * b)
  exact (φ.map_mul a b).symm

end HodgeLean.Foundations.Motives
