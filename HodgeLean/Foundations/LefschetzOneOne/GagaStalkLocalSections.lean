module

public import HodgeLean.Foundations.LefschetzOneOne.GagaEpiLocalSections

@[expose] public section

/-! # Local section lifts from one specified actual stalk map -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M N : SheafOfModules.{u} R}

/-- Surjectivity of one actual module stalk map lifts each target section on a neighbourhood of that point. -/
theorem moduleSheaf_local_section_of_stalk_surjective (f : M ⟶ N) (x : T)
    (hf : Function.Surjective ((sheafModuleStalkFunctor R x).map f))
    (U : Opens T) (t : N.val.obj (op U)) (hx : x ∈ U) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧
      ∃ s : M.val.obj (op V), f.val.app (op V) s =
        N.val.presheaf.map (homOfLE hVU).op t := by
  let a := (PresheafOfModules.toPresheaf R.obj).map f.val
  have ha : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map a) := hf
  obtain ⟨sₓ, hsₓ⟩ := ha (TopCat.Presheaf.germ N.val.presheaf U x hx t)
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf sₓ
  have hg := TopCat.Presheaf.germ_eq N.val.presheaf x hxV hx (a.app (op V) s) t (by
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV a s).symm.trans hsₓ)
  obtain ⟨W, hxW, hWV, hWU, hEq⟩ := hg
  refine ⟨W, leOfHom hWU, hxW, M.val.presheaf.map hWV.op s, ?_⟩
  exact (PresheafOfModules.naturality_apply f.val hWV.op s).trans hEq

#print axioms moduleSheaf_local_section_of_stalk_surjective
end HodgeLean.Foundations.LefschetzOneOne
