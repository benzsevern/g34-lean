module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensor
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerModuleColimits

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Tensoring abelian groups on the left preserves colimits. -/
theorem additiveGroupTensor_obj_preservesColimits (A : AddCommGrpCat.{0}) :
    PreservesColimits (additiveGroupTensorBifunctor.obj A) := by
  letI := additiveIntegerModuleFunctor_preservesColimits
  change PreservesColimits (additiveIntegerModuleFunctor ⋙
    tensorLeft (ModuleCat.of ℤ A) ⋙ (forget₂ (ModuleCat ℤ) AddCommGrpCat))
  infer_instance

end HodgeLean.Foundations.Motives
