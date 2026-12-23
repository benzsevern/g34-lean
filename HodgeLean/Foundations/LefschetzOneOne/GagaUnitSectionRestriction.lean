module

public import HodgeLean.Foundations.LefschetzOneOne.GagaFiniteSectionFamilyMap

@[expose] public section

/-! # Original unit generators under actual open restriction -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u

/-- The image of the original unit generator restricts to the image of the
original unit generator on every subordinate open. -/
theorem unitSectionHom_generator_restrict
    {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {N : SheafOfModules.{u} R} (h : SheafOfModules.unit R ⟶ N)
    (U V : Opens T) (hVU : V ≤ U) :
    h.val.app (op V) (1 : R.obj.obj (op V)) =
      N.val.presheaf.map (homOfLE hVU).op (h.val.app (op U) (1 : R.obj.obj (op U))) := by
  have hn := PresheafOfModules.naturality_apply h.val (homOfLE hVU).op
    (1 : R.obj.obj (op U))
  change h.val.app (op V) ((R.obj.map (homOfLE hVU).op).hom 1) = _ at hn
  rw [(R.obj.map (homOfLE hVU).op).hom.map_one] at hn
  exact hn

/-- Restriction of the original unit morphism is the actual local section
morphism of its original generator value. -/
theorem unitSectionHom_over_eq
    {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {N : SheafOfModules.{u} R} (h : SheafOfModules.unit R ⟶ N) (U : Opens T) :
    h.over U = overSectionHom N U (h.val.app (op U) (1 : R.obj.obj (op U))) := by
  apply (N.over U).unitHomEquiv.injective
  apply Subtype.ext
  funext V
  change h.val.app (op V.unop.left) (1 : R.obj.obj (op V.unop.left)) =
    (1 : R.obj.obj (op V.unop.left)) •
      N.val.presheaf.map V.unop.hom.op (h.val.app (op U) (1 : R.obj.obj (op U)))
  rw [one_smul]
  exact unitSectionHom_generator_restrict h U V.unop.left (leOfHom V.unop.hom)

#print axioms unitSectionHom_over_eq

#print axioms unitSectionHom_generator_restrict
end HodgeLean.Foundations.LefschetzOneOne
