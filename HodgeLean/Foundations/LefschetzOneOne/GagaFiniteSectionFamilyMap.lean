module

public import HodgeLean.Foundations.LefschetzOneOne.GagaOverSectionMap

@[expose] public section

/-! # Actual finite free maps from the original local section families -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M N : SheafOfModules.{u} R}

/-- Composition of the actual section morphism is the section morphism of
the actual image section, on the original open over site. -/
theorem overSectionHom_comp (f : M ⟶ N) (U : Opens T) (s : M.val.obj (op U)) :
    overSectionHom M U s ≫ f.over U = overSectionHom N U (f.val.app (op U) s) := by
  apply (N.over U).unitHomEquiv.injective
  apply Subtype.ext
  funext V
  change f.val.app (op V.unop.left)
    ((1 : R.obj.obj (op V.unop.left)) • M.val.presheaf.map V.unop.hom.op s) =
      (1 : R.obj.obj (op V.unop.left)) •
        N.val.presheaf.map V.unop.hom.op (f.val.app (op U) s)
  simp only [one_smul]
  exact PresheafOfModules.naturality_apply f.val V.unop.hom.op s

/-- The original section family supplies its actual free sheaf map
on the same open over site, using the original section morphisms. -/
def overSectionFamilyHom {ι : Type u} (M : SheafOfModules.{u} R)
    (U : Opens T) (t : ι → M.val.obj (op U)) :
    SheafOfModules.free (R := R.over U) ι ⟶ M.over U :=
  Sigma.desc (fun i => overSectionHom M U (t i))

/-- Composition of the actual free family map retains every original
image section on the same over site. -/
theorem overSectionFamilyHom_comp {ι : Type u} (f : M ⟶ N)
    (U : Opens T) (t : ι → M.val.obj (op U)) :
    overSectionFamilyHom M U t ≫ f.over U =
      overSectionFamilyHom N U (fun i => f.val.app (op U) (t i)) := by
  apply Sigma.hom_ext
  intro i
  simpa only [overSectionFamilyHom, Sigma.ι_desc_assoc, Sigma.ι_desc] using
    overSectionHom_comp f U (t i)

#print axioms overSectionFamilyHom_comp

#print axioms overSectionFamilyHom

#print axioms overSectionHom_comp
end HodgeLean.Foundations.LefschetzOneOne
