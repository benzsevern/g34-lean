module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-! # Tensor products of additive presheaves
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The tensor product over the integers, formed on sections of two additive presheaves. -/
def additiveTensorPresheaf {C : Type} [Category C]
    (F G : Cᵒᵖ ⥤ AddCommGrpCat) : Cᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((F.obj U) ⊗[ℤ] (G.obj U))
  map i := AddCommGrpCat.ofHom
    (TensorProduct.map (F.map i).hom.toIntLinearMap
      (G.map i).hom.toIntLinearMap).toAddMonoidHom
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change TensorProduct.map _ _ (a ⊗ₜ[ℤ] b) = a ⊗ₜ[ℤ] b
    rw [TensorProduct.map_tmul, F.map_id, G.map_id]
    rfl
  map_comp i j := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change TensorProduct.map _ _ (a ⊗ₜ[ℤ] b) =
      TensorProduct.map _ _ (TensorProduct.map _ _ (a ⊗ₜ[ℤ] b))
    simp only [TensorProduct.map_tmul, AddMonoidHom.coe_toIntLinearMap,
      F.map_comp, G.map_comp]
    rfl

end HodgeLean.Foundations.Motives
