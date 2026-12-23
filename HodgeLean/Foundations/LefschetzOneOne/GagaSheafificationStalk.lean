module

public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafStalk

@[expose] public section

/-! # Actual scalar-linear stalks under module sheafification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) (x : T)

/-- The actual module-sheafification unit gives a scalar-linear stalk map. -/
def moduleSheafificationStalkMap (M : PresheafOfModules.{u} R.obj) :
    (moduleStalkFunctor R.obj x).obj M ⟶
    (sheafModuleStalkFunctor R x).obj ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M) :=
  (moduleStalkFunctor R.obj x).map
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M)

/-- The actual module-sheafification unit is invertible on scalar-linear stalks. -/
theorem moduleSheafificationStalkMap_isIso (M : PresheafOfModules.{u} R.obj) :
    IsIso (moduleSheafificationStalkMap R x M) := by
  let F := forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x))
    AddCommGrpCat.{u}
  haveI : IsIso (F.map (moduleSheafificationStalkMap R x M)) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf R.obj).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M)))
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} M.presheaf
  exact isIso_of_reflects_iso (moduleSheafificationStalkMap R x M) F

#print axioms moduleSheafificationStalkMap
#print axioms moduleSheafificationStalkMap_isIso
end HodgeLean.Foundations.LefschetzOneOne
