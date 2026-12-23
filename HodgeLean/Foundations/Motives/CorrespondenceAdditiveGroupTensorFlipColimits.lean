module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorColimits

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Tensoring abelian groups on the right preserves colimits. -/
theorem additiveGroupTensor_flip_obj_preservesColimits (A : AddCommGrpCat.{0}) :
    PreservesColimits (additiveGroupTensorBifunctor.flip.obj A) := by
  letI := additiveIntegerModuleFunctor_preservesColimits
  letI : PreservesColimits (tensorRight (ModuleCat.of ℤ A)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
  change PreservesColimits (additiveIntegerModuleFunctor ⋙
    tensorRight (ModuleCat.of ℤ A) ⋙ (forget₂ (ModuleCat ℤ) AddCommGrpCat))
  infer_instance

end HodgeLean.Foundations.Motives
