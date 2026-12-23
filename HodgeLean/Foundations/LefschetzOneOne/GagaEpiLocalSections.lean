module

public import HodgeLean.Foundations.LefschetzOneOne.GagaSheafStalk
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-! # Actual local section lifts for epimorphisms of module sheaves -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M N : SheafOfModules.{u} R}

/-- Every actual target section of a module-sheaf epimorphism lifts near each point of its open. -/
theorem moduleSheaf_epi_local_section (f : M ⟶ N) [Epi f]
    (U : Opens T) (t : N.val.obj (op U)) (x : T) (hx : x ∈ U) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧
      ∃ s : M.val.obj (op V), f.val.app (op V) s =
        N.val.presheaf.map (homOfLE hVU).op t := by
  let a := (PresheafOfModules.toPresheaf R.obj).map f.val
  have hstalk (y : T) : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map a) := by
    change Function.Surjective ((sheafModuleStalkFunctor R y).map f)
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hl := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks a).mpr hstalk
  obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff a).mp hl U t x hx
  exact ⟨V, hVU, hxV, s, hs⟩

#print axioms moduleSheaf_epi_local_section
end HodgeLean.Foundations.LefschetzOneOne
