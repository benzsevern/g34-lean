module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorColimit
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheaf
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Stalks of the actual sectionwise tensor presheaf are tensor products of stalks. -/
def additiveTensorPresheafStalkIso (Y : TopCat.{0})
    (F G : TopCat.Presheaf AddCommGrpCat.{0} Y) (x : Y) :
    TopCat.Presheaf.stalk (additiveTensorPresheaf F G) x ≅
      (additiveGroupTensorBifunctor.obj (F.stalk x)).obj (G.stalk x) := by
  let i := (OpenNhds.inclusion x).op
  let K := i ⋙ F
  let L := i ⋙ G
  let T := Functor.diag (OpenNhds x)ᵒᵖ ⋙ Functor.uncurry.obj
    ((Functor.whiskeringLeft₂ AddCommGrpCat).obj K |>.obj L |>.obj
      additiveGroupTensorBifunctor)
  let e : (i ⋙ additiveTensorPresheaf F G) ≅ T :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.toIntLinearMap_injective
      apply TensorProduct.ext'
      intro a b
      rfl)
  exact HasColimit.isoOfNatIso e ≪≫ additiveFilteredTensorColimitIso _ K L

end HodgeLean.Foundations.Motives
