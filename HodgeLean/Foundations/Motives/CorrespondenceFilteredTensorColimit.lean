module

public import Mathlib.Algebra.Category.Grp.Colimits
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorFlipColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
public import Mathlib.CategoryTheory.Filtered.Final

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Integer tensor products commute with simultaneous filtered colimits. -/
def additiveFilteredTensorColimitIso (J : Type) [SmallCategory J] [IsFiltered J]
    (K L : J ⥤ AddCommGrpCat.{0}) :
    colimit (Functor.diag J ⋙ Functor.uncurry.obj
      ((Functor.whiskeringLeft₂ AddCommGrpCat).obj K |>.obj L |>.obj
        additiveGroupTensorBifunctor)) ≅
      (additiveGroupTensorBifunctor.obj (colimit K)).obj (colimit L) := by
  letI (A : AddCommGrpCat.{0}) := additiveGroupTensor_obj_preservesColimits A
  letI (A : AddCommGrpCat.{0}) := additiveGroupTensor_flip_obj_preservesColimits A
  exact Functor.Final.colimitIso (Functor.diag J) _ ≪≫
    PreservesColimit₂.isoColimitUncurryWhiskeringLeft₂ K L additiveGroupTensorBifunctor

end HodgeLean.Foundations.Motives
