module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestrictionMaps

@[expose] public section

/-! The structure module generator under the actual open restriction adjunction. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe u

/-- The unit of restriction on the structure module is the literal ring restriction morphism.
Source: Mathlib SheafOfModules.pushforwardPushforwardAdj_unit_app_val_app. -/
theorem overAdjunction_unit_structure {T : TopCat.{u}}
    (R : TopCat.Sheaf RingCat.{u} T) (U : TopologicalSpace.Opens T) :
    (SheafOfModules.overPushforwardOverAdj (R := R) U).unit.app
        (SheafOfModules.unit R) =
      SheafOfModules.unitToPushforwardObjUnit
        (SheafOfModules.pushforwardOver (R := R) U) := by
  ext V x
  rfl

#print axioms overAdjunction_unit_structure
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
