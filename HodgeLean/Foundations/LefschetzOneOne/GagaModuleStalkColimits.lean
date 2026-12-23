module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import HodgeLean.Foundations.LefschetzOneOne.GagaModuleStalk
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section

/-! # Colimits of the actual linear module stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : T.Presheaf RingCat.{u}) (x : T)

/-- The actual linear stalk functor preserves colimits. -/
instance moduleStalkFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (moduleStalkFunctor R x) := by
  letI : PreservesColimitsOfSize.{u, u} (PresheafOfModules.toPresheaf.{u} R) := inferInstance
  letI : PreservesColimitsOfSize.{u, u}
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := inferInstance
  letI : ReflectsColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u}) :=
    { reflectsColimitsOfShape := fun {_} _ ↦ inferInstance }
  letI : PreservesColimitsOfSize.{u, u}
      (moduleStalkFunctor R x ⋙ forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u}) :=
    preservesColimits_of_natIso (moduleStalkForgetIso R x).symm
  exact preservesColimits_of_reflects_of_preserves (moduleStalkFunctor R x)
    (forget₂ (ModuleCat.{u} (R.stalk x)) AddCommGrpCat.{u})

/-- Addition of module arrows is retained on actual germs. -/
instance moduleStalkFunctor_additive : (moduleStalkFunctor R x).Additive where
  map_add {M N} f g := by
    ext m
    obtain ⟨U, hx, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := T) M.presheaf m
    change moduleStalkMap (f + g) x (TopCat.Presheaf.germ M.presheaf U x hx m) =
      moduleStalkMap f x (TopCat.Presheaf.germ M.presheaf U x hx m) +
        moduleStalkMap g x (TopCat.Presheaf.germ M.presheaf U x hx m)
    rw [moduleStalkMap_germ, moduleStalkMap_germ, moduleStalkMap_germ]
    exact map_add (TopCat.Presheaf.germ N.presheaf U x hx).hom _ _

/-- The actual presheaf cokernel has the cokernel of the actual linear stalk map as stalk. -/
def moduleStalkCokernelIso {M N : PresheafOfModules.{u} R} (f : M ⟶ N) :
    (moduleStalkFunctor R x).obj (cokernel f) ≅
      cokernel ((moduleStalkFunctor R x).map f) :=
  PreservesCokernel.iso (moduleStalkFunctor R x) f

/-- This comparison retains the quotient projection. -/
theorem moduleStalkCokernelIso_projection {M N : PresheafOfModules.{u} R} (f : M ⟶ N) :
    (moduleStalkFunctor R x).map (cokernel.π f) ≫ (moduleStalkCokernelIso R x f).hom =
      cokernel.π ((moduleStalkFunctor R x).map f) :=
  PreservesCokernel.π_iso_hom (moduleStalkFunctor R x) f

#print axioms moduleStalkCokernelIso
#print axioms moduleStalkCokernelIso_projection
#print axioms moduleStalkFunctor_additive
#print axioms moduleStalkFunctor_preservesColimits
end HodgeLean.Foundations.LefschetzOneOne
