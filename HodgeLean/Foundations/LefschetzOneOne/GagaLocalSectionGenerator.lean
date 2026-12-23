module

public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafificationLocalIso
public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafificationStalk
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator

@[expose] public section

/-! # Actual global sheaf morphisms representing sections on one open -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The actual sheafification of the free module on an open's representable presheaf. -/
def openSectionGenerator (U : Opens T) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))

/-- The actual free-presheaf map corresponding to the specified local section. -/
def openSectionGeneratorPresheafMap (M : SheafOfModules.{u} R) (U : Opens T)
    (m : M.val.obj (op U)) :
    (PresheafOfModules.free R.obj).obj (yoneda.obj U) ⟶
      (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M :=
  PresheafOfModules.freeYonedaEquiv.symm m

/-- A specified local section gives an actual global module-sheaf morphism from its open generator. -/
def openSectionGeneratorMap (M : SheafOfModules.{u} R) (U : Opens T) (m : M.val.obj (op U)) :
    openSectionGenerator (R := R) U ⟶ M :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm
    (openSectionGeneratorPresheafMap M U m)

/-- This global sheaf map retains the specified local section under the actual adjunction unit. -/
theorem openSectionGeneratorMap_unit (M : SheafOfModules.{u} R) (U : Opens T)
    (m : M.val.obj (op U)) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((PresheafOfModules.free R.obj).obj (yoneda.obj U)) ≫
      (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
        (openSectionGeneratorMap M U m) =
      PresheafOfModules.freeYonedaEquiv.symm m := by
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The actual sheafified representable generator maps to the originally specified local section. -/
theorem openSectionGeneratorMap_generator (M : SheafOfModules.{u} R) (U : Opens T)
    (m : M.val.obj (op U)) :
    (openSectionGeneratorMap M U m).val.app (op U)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((PresheafOfModules.free R.obj).obj (yoneda.obj U))).app (op U)
          (ModuleCat.freeMk (𝟙 U))) = m := by
  have he := congrArg (fun h ↦ h.app (op U) (ModuleCat.freeMk (𝟙 U)))
    (openSectionGeneratorMap_unit M U m)
  exact he.trans (PresheafOfModules.freeYonedaEquiv_symm_app
    ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M) U m)

/-- A section giving an invertible presheaf map locally gives an invertible actual sheaf map there. -/
theorem openSectionGeneratorMap_over_isIso (M : SheafOfModules.{u} R) (U : Opens T)
    (m : M.val.obj (op U))
    [IsIso ((overAdditivePresheafFunctor R U).map (openSectionGeneratorPresheafMap M U m))] :
    IsIso ((openSectionGeneratorMap M U m).over U) := by
  letI := sheafification_over_isIso R U (openSectionGeneratorPresheafMap M U m)
  unfold openSectionGeneratorMap
  rw [Adjunction.homEquiv_counit]
  change IsIso ((SheafOfModules.overFunctor R U).map
    ((PresheafOfModules.sheafification (𝟙 R.obj)).map (openSectionGeneratorPresheafMap M U m) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M))
  rw [Functor.map_comp]
  infer_instance

/-- A representable basis section maps to the restriction of the specified local section. -/
theorem openSectionGeneratorPresheafMap_freeMk (M : SheafOfModules.{u} R)
    (U V : Opens T) (hV : V ≤ U) (m : M.val.obj (op U)) :
    (openSectionGeneratorPresheafMap M U m).app (op V)
      (ModuleCat.freeMk (homOfLE hV)) = M.val.presheaf.map (homOfLE hV).op m := by
  change (ModuleCat.freeDesc (M := M.val.obj (op V))
    (↾fun i : V ⟶ U ↦ M.val.presheaf.map i.op m))
      (ModuleCat.freeMk (homOfLE hV)) = M.val.presheaf.map (homOfLE hV).op m
  exact ModuleCat.freeDesc_apply _ _

#print axioms openSectionGeneratorPresheafMap_freeMk
#print axioms openSectionGeneratorPresheafMap
#print axioms openSectionGeneratorMap_over_isIso
#print axioms openSectionGeneratorMap_generator
#print axioms openSectionGenerator
#print axioms openSectionGeneratorMap
#print axioms openSectionGeneratorMap_unit
end HodgeLean.Foundations.LefschetzOneOne
