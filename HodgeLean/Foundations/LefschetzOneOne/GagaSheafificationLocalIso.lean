module

public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafificationStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting

@[expose] public section

/-! # Local module isomorphisms under actual sheafification -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) (U : Opens T)

/-- The actual additive presheaf restricted to the open subsite. -/
def overAdditivePresheafFunctor :
    PresheafOfModules.{u} R.obj ⥤ ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  PresheafOfModules.toPresheaf R.obj ⋙
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Over.forget U).op

/-- A module-presheaf map invertible on an open subsite remains so after sheafification. -/
theorem sheafification_over_isIso {M N : PresheafOfModules.{u} R.obj} (f : M ⟶ N)
    [IsIso ((overAdditivePresheafFunctor R U).map f)] :
    IsIso (((PresheafOfModules.sheafification (𝟙 R.obj)).map f).over U) := by
  let A := SheafOfModules.toSheaf (R.over U)
  haveI : IsIso (A.map (((PresheafOfModules.sheafification (𝟙 R.obj)).map f).over U)) := by
    let e := Functor.isoWhiskerLeft (PresheafOfModules.toPresheaf R.obj)
      ((Over.forget U).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u}
        ((Opens.grothendieckTopology T).over U) (Opens.grothendieckTopology T))
    exact (NatIso.isIso_map_iff e f).mp
      (inferInstanceAs (IsIso ((presheafToSheaf ((Opens.grothendieckTopology T).over U)
        AddCommGrpCat.{u}).map ((overAdditivePresheafFunctor R U).map f))))
  exact isIso_of_reflects_iso _ A

#print axioms overAdditivePresheafFunctor
#print axioms sheafification_over_isIso
end HodgeLean.Foundations.LefschetzOneOne
