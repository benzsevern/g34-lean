module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationLocalFrames
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk

@[expose] public section

/-! # Actual frame coordinates retained on smaller open subsites -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u

/-- Restricting a specified frame retains its coordinate on every subordinate actual section. -/
theorem restrictOverFrame_coordinate {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {M : SheafOfModules.{u} R}
    {U V : Opens T} (e : M.over U ≅ SheafOfModules.unit (R.over U)) (hVU : V ≤ U)
    (W : Opens T) (hWV : W ≤ V) (m : M.val.obj (op W)) :
    localSheafFrameCoordinate (restrictOverFrame e hVU) W hWV m =
      localSheafFrameCoordinate e W (hWV.trans hVU) m := rfl

#print axioms restrictOverFrame_coordinate
end HodgeLean.Foundations.LefschetzOneOne
