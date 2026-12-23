module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheaf

@[expose] public section

/-! # Natural bilinear maps of additive presheaves
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A natural integer-bilinear map induces a map from the sectionwise tensor product. -/
def additiveTensorPresheafLift {C : Type} [Category C]
    (F G H : Cᵒᵖ ⥤ AddCommGrpCat)
    (B : ∀ U, F.obj U →ₗ[ℤ] G.obj U →ₗ[ℤ] H.obj U)
    (hB : ∀ {U V} (i : U ⟶ V) (a : F.obj U) (b : G.obj U),
      H.map i (B U a b) = B V (F.map i a) (G.map i b)) :
    additiveTensorPresheaf F G ⟶ H where
  app U := AddCommGrpCat.ofHom (TensorProduct.lift (B U)).toAddMonoidHom
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change TensorProduct.lift (B V)
      (TensorProduct.map (F.map i).hom.toIntLinearMap (G.map i).hom.toIntLinearMap
        (a ⊗ₜ[ℤ] b)) = H.map i (TensorProduct.lift (B U) (a ⊗ₜ[ℤ] b))
    rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact (hB i a b).symm

end HodgeLean.Foundations.Motives
