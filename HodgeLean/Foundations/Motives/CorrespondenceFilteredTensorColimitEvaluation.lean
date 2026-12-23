module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorColimit

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The filtered tensor comparison sends a tensor at one index to the two colimit inclusions. -/
theorem additiveFilteredTensorColimitIso_ι (J : Type) [SmallCategory J] [IsFiltered J]
    (K L : J ⥤ AddCommGrpCat.{0}) (j : J) :
    colimit.ι (Functor.diag J ⋙ Functor.uncurry.obj
      ((Functor.whiskeringLeft₂ AddCommGrpCat).obj K |>.obj L |>.obj
        additiveGroupTensorBifunctor)) j ≫
      (additiveFilteredTensorColimitIso J K L).hom =
    (additiveGroupTensorBifunctor.map (colimit.ι K j)).app (L.obj j) ≫
      (additiveGroupTensorBifunctor.obj (colimit K)).map (colimit.ι L j) := by
  letI (A : AddCommGrpCat.{0}) := additiveGroupTensor_obj_preservesColimits A
  letI (A : AddCommGrpCat.{0}) := additiveGroupTensor_flip_obj_preservesColimits A
  simp only [additiveFilteredTensorColimitIso, Iso.trans_hom, Category.assoc,
    Functor.Final.ι_colimitIso_hom_assoc,
    PreservesColimit₂.ι_comp_isoColimitUncurryWhiskeringLeft₂_hom]
  rfl

end HodgeLean.Foundations.Motives
