module

public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public section

/-! # Actual global sections as morphisms from the structure module -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    (M : SheafOfModules.{u} R)

/-- A specified global section gives an actual structure-module morphism into its module sheaf. -/
def globalSectionMorph (s : M.val.obj (op ⊤)) : SheafOfModules.unit R ⟶ M :=
  M.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun V ↦ M.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op s) (by
      intro V W f
      rw [← PresheafOfModules.map_comp_apply]
      rfl))

/-- The actual section morphism sends the global unit to its originally specified section. -/
theorem globalSectionMorph_top_one (s : M.val.obj (op ⊤)) :
    (globalSectionMorph R M s).val.app (op ⊤) (1 : R.obj.obj (op ⊤)) = s := by
  change (1 : R.obj.obj (op ⊤)) • M.val.presheaf.map (𝟙 (op ⊤)) s = s
  exact (congrArg (fun m : M.val.obj (op ⊤) ↦ (1 : R.obj.obj (op ⊤)) • m)
    (congr($(M.val.presheaf.map_id (op ⊤)) s))).trans (one_smul _ s)

/-- The global unit image detects equality of actual structure-module morphisms into any module sheaf. -/
theorem globalSectionMorph_ext_top_one (f g : SheafOfModules.unit R ⟶ M)
    (h : f.val.app (op ⊤) (1 : R.obj.obj (op ⊤)) =
      g.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  apply Subtype.ext
  funext V
  have hf := PresheafOfModules.naturality_apply f.val
    (homOfLE (le_top : V.unop ≤ ⊤)).op (1 : R.obj.obj (op ⊤))
  have hg := PresheafOfModules.naturality_apply g.val
    (homOfLE (le_top : V.unop ≤ ⊤)).op (1 : R.obj.obj (op ⊤))
  change f.val.app V (R.obj.map (homOfLE le_top).op 1) =
    M.val.presheaf.map (homOfLE le_top).op (f.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) at hf
  change g.val.app V (R.obj.map (homOfLE le_top).op 1) =
    M.val.presheaf.map (homOfLE le_top).op (g.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) at hg
  rw [(R.obj.map (homOfLE le_top).op).hom.map_one] at hf hg
  exact hf.trans ((congrArg (M.val.presheaf.map (homOfLE le_top).op) h).trans hg.symm)

/-- Actual global module sections and structure-module arrows are identified by evaluation at one. -/
def globalSectionMorphEquiv : (SheafOfModules.unit R ⟶ M) ≃ M.val.obj (op ⊤) where
  toFun f := f.val.app (op ⊤) (1 : R.obj.obj (op ⊤))
  invFun := globalSectionMorph R M
  left_inv f := globalSectionMorph_ext_top_one R M _ _ (globalSectionMorph_top_one R M _)
  right_inv := globalSectionMorph_top_one R M

/-- Actual module arrows send section morphisms to the morphisms represented by the actual image sections. -/
theorem globalSectionMorph_comp {N : SheafOfModules.{u} R} (f : M ⟶ N)
    (s : M.val.obj (op ⊤)) :
    globalSectionMorph R M s ≫ f = globalSectionMorph R N (f.val.app (op ⊤) s) := by
  apply globalSectionMorph_ext_top_one
  change f.val.app (op ⊤) ((globalSectionMorph R M s).val.app (op ⊤)
    (1 : R.obj.obj (op ⊤))) = _
  rw [globalSectionMorph_top_one, globalSectionMorph_top_one]

#print axioms globalSectionMorph_comp

#print axioms globalSectionMorphEquiv

#print axioms globalSectionMorph_ext_top_one

#print axioms globalSectionMorph
#print axioms globalSectionMorph_top_one
end HodgeLean.Foundations.LefschetzOneOne
