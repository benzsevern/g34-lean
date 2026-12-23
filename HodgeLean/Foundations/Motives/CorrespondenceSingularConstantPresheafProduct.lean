module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSingularConstantCochainProduct
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # Multiplicativity of the actual singular zero augmentation on presheaves
-/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual constant-to-singular zero augmentation respects the actual tensor presheaf multiplication. -/
theorem constantsToSingularCochainZero_product (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheafMap (AlgebraicTopology.Singular.constantsToSingularCochainZero R Y)
        (AlgebraicTopology.Singular.constantsToSingularCochainZero R Y) ≫
      singularCochainPresheafProductOf R Y (rfl : 0 + 0 = 0) =
    constantAdditivePresheafProduct R Y ≫ AlgebraicTopology.Singular.constantsToSingularCochainZero R Y := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change R at a b
  change HodgeLean.Foundations.Singular.cupCochain ((Opens.toTopCat Y).obj U.unop) 0 0
    (AlgebraicTopology.Singular.constantSingularZeroCochain R Y U a)
    (AlgebraicTopology.Singular.constantSingularZeroCochain R Y U b) =
    AlgebraicTopology.Singular.constantSingularZeroCochain R Y U (a * b)
  exact constantSingularZeroCochain_mul R Y U a b

end HodgeLean.Foundations.Motives
