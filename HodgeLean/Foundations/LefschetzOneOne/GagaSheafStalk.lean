module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import HodgeLean.Foundations.LefschetzOneOne.GagaModuleStalkColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section

/-! # Linear stalks of sheaves of modules -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}}

/-- Forgetting the scalar action on module sheaves preserves small colimits. -/
instance moduleSheafToSheaf_preservesColimits
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) where
  preservesColimitsOfShape {J} := by
    intro _
    constructor
    intro K
    let L := PresheafOfModules.sheafification (𝟙 R.obj)
    let I := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    let G := SheafOfModules.toSheaf.{u} R
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
    letI : L.IsLeftAdjoint := adj.isLeftAdjoint
    haveI : PreservesColimitsOfSize.{u, u} (L ⋙ G) :=
      preservesColimits_of_natIso
        (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
    haveI : PreservesColimit ((K ⋙ I) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (K ⋙ I)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (K ⋙ I)))
    exact preservesColimit_of_iso_diagram G
      (Functor.associator K I L ≪≫ Functor.isoWhiskerLeft K (asIso adj.counit))

variable (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) (x : T)

/-- The actual stalk with its scalar action, for a sheaf of modules. -/
def sheafModuleStalkFunctor : SheafOfModules.{u} R ⥤ ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x) :=
  SheafOfModules.forget R ⋙ moduleStalkFunctor R.obj x

/-- Forgetting its scalars gives the ordinary additive sheaf stalk. -/
def sheafModuleStalkForgetIso :
    sheafModuleStalkFunctor R x ⋙ forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x)) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro M N f; ext m; rfl)

/-- The linear sheaf stalk preserves colimits, including the specified sheaf cokernel. -/
instance sheafModuleStalkFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (sheafModuleStalkFunctor R x) := by
  letI : PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) :=
    moduleSheafToSheaf_preservesColimits R
  letI : (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).IsLeftAdjoint := inferInstance
  letI : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.toSheaf R ⋙ (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)) := inferInstance
  letI : PreservesColimitsOfSize.{u, u}
      (sheafModuleStalkFunctor R x ⋙
        forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x))
          AddCommGrpCat.{u}) :=
    preservesColimits_of_natIso (sheafModuleStalkForgetIso R x).symm
  letI : ReflectsColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x))
        AddCommGrpCat.{u}) :=
    { reflectsColimitsOfShape := fun {_} _ ↦ inferInstance }
  exact preservesColimits_of_reflects_of_preserves (sheafModuleStalkFunctor R x)
    (forget₂ _ AddCommGrpCat.{u})

/-- Scalar-linear sheaf stalk maps preserve addition. -/
instance sheafModuleStalkFunctor_additive : (sheafModuleStalkFunctor R x).Additive :=
  inferInstanceAs (SheafOfModules.forget R ⋙ moduleStalkFunctor R.obj x).Additive

/-- The specified sheaf cokernel has the specified cokernel of linear stalk maps as stalk. -/
def sheafModuleStalkCokernelIso {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (sheafModuleStalkFunctor R x).obj (cokernel f) ≅
      cokernel ((sheafModuleStalkFunctor R x).map f) :=
  PreservesCokernel.iso (sheafModuleStalkFunctor R x) f

/-- Its comparison keeps the actual quotient projection. -/
theorem sheafModuleStalkCokernelIso_projection {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (sheafModuleStalkFunctor R x).map (cokernel.π f) ≫
        (sheafModuleStalkCokernelIso R x f).hom =
      cokernel.π ((sheafModuleStalkFunctor R x).map f) :=
  PreservesCokernel.π_iso_hom (sheafModuleStalkFunctor R x) f

/-- A finite target stalk gives a finite stalk for the specified sheaf cokernel. -/
theorem sheafModuleStalkCokernel_finite {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    [Module.Finite (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x)
      ((sheafModuleStalkFunctor R x).obj N)] :
    Module.Finite (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T) R.obj x)
      ((sheafModuleStalkFunctor R x).obj (cokernel f)) := by
  let q := (sheafModuleStalkFunctor R x).map (cokernel.π f)
  haveI : Epi q := inferInstance
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).mp inferInstance)

#print axioms sheafModuleStalkCokernel_finite
#print axioms sheafModuleStalkFunctor_additive
#print axioms sheafModuleStalkCokernelIso
#print axioms sheafModuleStalkCokernelIso_projection
#print axioms sheafModuleStalkFunctor_preservesColimits
#print axioms sheafModuleStalkFunctor
#print axioms sheafModuleStalkForgetIso
#print axioms moduleSheafToSheaf_preservesColimits
end HodgeLean.Foundations.LefschetzOneOne
