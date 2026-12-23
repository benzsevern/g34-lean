module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalIsoStalk

@[expose] public section

/-! # Global detection from actual open-subsite module maps -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} T}
variable {M N : SheafOfModules.{u} R}

/-- Actual module arrows invertible on a neighbourhood of every point are invertible globally. -/
theorem sheafModuleMap_isIso_of_over_cover (f : M ⟶ N)
    (h : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ IsIso (f.over U)) : IsIso f := by
  let F := SheafOfModules.toSheaf R
  haveI (x : T) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (F.map f).hom) := by
    obtain ⟨U, hx, hU⟩ := h x
    letI := hU
    letI := sheafModuleStalkMap_isIso_of_over hx f
    exact inferInstanceAs (IsIso ((forget₂ (ModuleCat.{u}
      (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x)) AddCommGrpCat.{u}).map
        ((sheafModuleStalkFunctor R x).map f)))
  haveI : IsIso (F.map f) := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (F.map f)
  exact isIso_of_reflects_iso f F

#print axioms sheafModuleMap_isIso_of_over_cover
end HodgeLean.Foundations.LefschetzOneOne
