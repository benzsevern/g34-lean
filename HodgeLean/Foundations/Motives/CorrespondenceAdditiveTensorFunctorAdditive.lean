module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorFunctor
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

/-! # Additivity in the second tensor factor
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Actual sectionwise tensoring is additive in its varying second factor. -/
instance additiveTensorPresheafFunctor_additive {C : Type} [Category C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat) : (additiveTensorPresheafFunctor F).Additive where
  map_add {G G'} g h := by
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change a ⊗ₜ[ℤ] ((g.app U) b + (h.app U) b) =
      a ⊗ₜ[ℤ] ((g.app U) b) + a ⊗ₜ[ℤ] ((h.app U) b)
    exact TensorProduct.tmul_add _ _ _

end HodgeLean.Foundations.Motives
