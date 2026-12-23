module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkGerm

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of the tensor-stalk isomorphism on a germ of a pure tensor. -/
theorem additiveTensorPresheafStalkIso_tmul (Y : TopCat.{0})
    (F G : TopCat.Presheaf AddCommGrpCat.{0} Y) (U : Opens Y) (x : Y) (hx : x ∈ U)
    (a : F.obj (op U)) (b : G.obj (op U)) :
    (additiveTensorPresheafStalkIso Y F G x).hom
      (TopCat.Presheaf.germ (additiveTensorPresheaf F G) U x hx (a ⊗ₜ[ℤ] b)) =
      F.germ U x hx a ⊗ₜ[ℤ] G.germ U x hx b := by
  exact ConcreteCategory.congr_hom (additiveTensorPresheafStalkIso_germ Y F G U x hx)
    (a ⊗ₜ[ℤ] b)

end HodgeLean.Foundations.Motives
