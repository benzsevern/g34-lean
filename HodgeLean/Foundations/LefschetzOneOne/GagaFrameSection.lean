module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk

@[expose] public section

/-! # The actual local generator selected by a rank-one frame -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M : SheafOfModules.{u} R} {U : Opens T}

/-- The frame inverse sends one to its actual generator on the frame open. -/
def localFrameSection (e : M.over U ≅ SheafOfModules.unit (R.over U)) : M.val.obj (op U) :=
  e.inv.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))

/-- The specified frame gives coordinate one to this generator. -/
theorem localFrameSection_coordinate (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    localSheafFrameCoordinate e U le_rfl (localFrameSection e) = (1 : R.obj.obj (op U)) := by
  have he := congrArg (fun h : SheafOfModules.unit (R.over U) ⟶ SheafOfModules.unit (R.over U) ↦
    h.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))) e.inv_hom_id
  exact he

/-- Its restriction has coordinate one on every subordinate open. -/
theorem localFrameSection_restrict (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (V : Opens T) (hV : V ≤ U) :
    localSheafFrameCoordinate e V hV (M.val.presheaf.map (homOfLE hV).op (localFrameSection e)) = (1 : R.obj.obj (op V)) := by
  rw [localSheafFrameCoordinate_restrict e U V le_rfl hV hV, localFrameSection_coordinate]
  exact (R.obj.map (homOfLE hV).op).hom.map_one

#print axioms localFrameSection
#print axioms localFrameSection_coordinate
#print axioms localFrameSection_restrict
end HodgeLean.Foundations.LefschetzOneOne
