module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorSections

@[expose] public section

/-! # Actual right unit for ringed-space tensor sheaves -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}

/-- The actual right tensor unit, obtained from the presheaf right unit and sheafification. -/
def rightUnitIso (M : SheafOfModules.{u} (scalarSheaf R)) :
    tensor R M (SheafOfModules.unit _) ≅ M :=
  (PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).mapIso
    (MonoidalCategory.rightUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)) ≪≫
  asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)).counit.app M)

/-- The actual right tensor unit retains the presheaf scalar-action adjoint. -/
theorem rightUnitIso_adjunct (M : SheafOfModules.{u} (scalarSheaf R)) :
    PresheafOfModules.sheafificationHomEquiv (𝟙 (scalarSheaf R).obj) (rightUnitIso M).hom =
      (MonoidalCategory.rightUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)).hom := by
  let D := PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)
  change D.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).map
      (MonoidalCategory.rightUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)).hom ≫
        D.counit.app M) = _
  rw [Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_symm_id]
  erw [Equiv.apply_symm_apply]
  exact Category.comp_id _

/-- The actual right unit evaluates pure sections by the specified scalar action. -/
theorem rightUnitIso_pure (M : SheafOfModules.{u} (scalarSheaf R))
    (U : TopologicalSpace.Opens T) (s : M.val.obj (op U)) (a : R.obj.obj (op U)) :
    (rightUnitIso M).hom.val.app (op U) (pure R M (SheafOfModules.unit _) U s a) = a • s := by
  exact congrArg (fun h ↦ h.app (op U) (s ⊗ₜ[R.obj.obj (op U)] a)) (rightUnitIso_adjunct M)

/-- The actual right unit retains the original module morphism. -/
theorem rightUnitIso_naturality {M N : SheafOfModules.{u} (scalarSheaf R)} (f : M ⟶ N) :
    map f (𝟙 (SheafOfModules.unit _)) ≫ (rightUnitIso N).hom = (rightUnitIso M).hom ≫ f := by
  apply hom_ext
  intro U s a
  change (rightUnitIso N).hom.val.app (op U)
    ((map f (𝟙 (SheafOfModules.unit _))).val.app (op U) (pure R M _ U s a)) =
    f.val.app (op U) ((rightUnitIso M).hom.val.app (op U) (pure R M _ U s a))
  rw [map_pure, rightUnitIso_pure, rightUnitIso_pure]
  exact ((f.val.app (op U)).hom.map_smul a s).symm

#print axioms rightUnitIso
#print axioms rightUnitIso_adjunct
#print axioms rightUnitIso_pure
#print axioms rightUnitIso_naturality
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
