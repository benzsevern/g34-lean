module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import HodgeLean.Foundations.LefschetzOneOne.GagaEpiLocalSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

@[expose] public section

/-! # Actual maps on open subsites representing local module sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The actual local section gives a structure-module morphism on its open subsite. -/
def overSectionHom (M : SheafOfModules.{u} R) (U : Opens T) (s : M.val.obj (op U)) :
    SheafOfModules.unit (R.over U) ⟶ M.over U :=
  (M.over U).unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun V ↦ M.val.map V.unop.hom.op s) (by
      intro V W f
      change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) = M.val.map W.unop.hom.op s
      rw [← PresheafOfModules.map_comp_apply]
      rfl))

/-- The local section morphism uses the actual subordinate-open restriction. -/
theorem overSectionHom_app (M : SheafOfModules.{u} R) (U V : Opens T) (hVU : V ≤ U)
    (s : M.val.obj (op U)) (r : R.obj.obj (op V)) :
    (overSectionHom M U s).val.app (op (Over.mk (homOfLE hVU))) r =
      r • M.val.presheaf.map (homOfLE hVU).op s := rfl

/-- The local structure-module map retains the actual specified generator on its own open. -/
theorem overSectionHom_generator (M : SheafOfModules.{u} R) (U : Opens T) (s : M.val.obj (op U)) :
    (overSectionHom M U s).val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U)) = s := by
  change (1 : R.obj.obj (op U)) • M.val.presheaf.map (𝟙 (op U)) s = s
  exact (congrArg (fun m : M.val.obj (op U) ↦ (1 : R.obj.obj (op U)) • m)
    (congr($(M.val.presheaf.map_id (op U)) s))).trans (one_smul (R.obj.obj (op U)) s)

/-- An actual local lift of one gives a right inverse to the actual restricted projection. -/
theorem overSectionHom_comp_unit (M : SheafOfModules.{u} R)
    (q : M ⟶ SheafOfModules.unit R) (U : Opens T) (s : M.val.obj (op U))
    (hs : q.val.app (op U) s = (1 : R.obj.obj (op U))) :
    overSectionHom M U s ≫ q.over U = 𝟙 (SheafOfModules.unit (R.over U)) := by
  apply (SheafOfModules.unit (R.over U)).unitHomEquiv.injective
  apply Subtype.ext
  funext V
  change q.val.app (op V.unop.left)
    ((1 : R.obj.obj (op V.unop.left)) • M.val.presheaf.map V.unop.hom.op s) =
      (1 : R.obj.obj (op V.unop.left))
  rw [one_smul]
  calc
    _ = R.obj.map V.unop.hom.op (q.val.app (op U) s) :=
      PresheafOfModules.naturality_apply q.val V.unop.hom.op s
    _ = 1 := by rw [hs]; exact (R.obj.map V.unop.hom.op).hom.map_one

/-- Every epimorphism onto the actual structure module has an actual splitting near each point. -/
theorem moduleSheaf_epi_unit_locally_split {M : SheafOfModules.{u} R}
    (q : M ⟶ SheafOfModules.unit R) [Epi q] (x : T) :
    ∃ U : Opens T, x ∈ U ∧ ∃ s : SheafOfModules.unit (R.over U) ⟶ M.over U,
      s ≫ q.over U = 𝟙 (SheafOfModules.unit (R.over U)) := by
  obtain ⟨U, hU, hxU, s, hs⟩ := moduleSheaf_epi_local_section q ⊤
    (1 : R.obj.obj (op ⊤)) x trivial
  have hs' : q.val.app (op U) s = (1 : R.obj.obj (op U)) :=
    hs.trans (R.obj.map (homOfLE hU).op).hom.map_one
  exact ⟨U, hxU, overSectionHom M U s, overSectionHom_comp_unit M q U s hs'⟩

#print axioms overSectionHom
#print axioms overSectionHom_app
#print axioms overSectionHom_generator
#print axioms overSectionHom_comp_unit
#print axioms moduleSheaf_epi_unit_locally_split
end HodgeLean.Foundations.LefschetzOneOne
