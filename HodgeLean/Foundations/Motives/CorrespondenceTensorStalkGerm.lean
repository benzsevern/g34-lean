module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafStalk
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorColimitEvaluation

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor-stalk comparison carries germs to tensors of germs. -/
theorem additiveTensorPresheafStalkIso_germ (Y : TopCat.{0})
    (F G : TopCat.Presheaf AddCommGrpCat.{0} Y) (U : Opens Y) (x : Y) (hx : x ∈ U) :
    TopCat.Presheaf.germ (additiveTensorPresheaf F G) U x hx ≫
      (additiveTensorPresheafStalkIso Y F G x).hom =
    (additiveGroupTensorBifunctor.map (F.germ U x hx)).app (G.obj (op U)) ≫
      (additiveGroupTensorBifunctor.obj (F.stalk x)).map (G.germ U x hx) := by
  simp only [additiveTensorPresheafStalkIso, TopCat.Presheaf.germ, Iso.trans_hom,
    Category.assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
    NatIso.ofComponents_hom_app, Iso.refl_hom, Category.id_comp]
  exact additiveFilteredTensorColimitIso_ι (OpenNhds x)ᵒᵖ
    ((OpenNhds.inclusion x).op ⋙ F) ((OpenNhds.inclusion x).op ⋙ G)
    (op (⟨U, hx⟩ : OpenNhds x))

end HodgeLean.Foundations.Motives
