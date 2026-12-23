module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensor

@[expose] public section

/-! # Scalar and restriction formulas for actual ringed-space tensors -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} T)
variable (M N : SheafOfModules.{u} (scalarSheaf R))

/-- Pure sections are additive in the left factor. -/
theorem pure_add_left (U : TopologicalSpace.Opens T)
    (s s' : M.val.obj (op U)) (t : N.val.obj (op U)) :
    pure R M N U (s + s') t = pure R M N U s t + pure R M N U s' t := by
  simp only [pure, TensorProduct.add_tmul, map_add]

/-- Pure sections are additive in the right factor. -/
theorem pure_add_right (U : TopologicalSpace.Opens T)
    (s : M.val.obj (op U)) (t t' : N.val.obj (op U)) :
    pure R M N U s (t + t') = pure R M N U s t + pure R M N U s t' := by
  simp only [pure, TensorProduct.tmul_add, map_add]

/-- The left scalar action on pure sections is the specified ring-sheaf action. -/
theorem pure_smul_left (U : TopologicalSpace.Opens T) (a : R.obj.obj (op U))
    (s : M.val.obj (op U)) (t : N.val.obj (op U)) :
    pure R M N U (a • s) t = a • pure R M N U s t := by
  change (tensorPresheafUnit R M N).app (op U) (a • (s ⊗ₜ[R.obj.obj (op U)] t)) = _
  exact ((tensorPresheafUnit R M N).app (op U)).hom.map_smul a _

/-- The right scalar action gives the same actual tensor action. -/
theorem pure_smul_right (U : TopologicalSpace.Opens T) (a : R.obj.obj (op U))
    (s : M.val.obj (op U)) (t : N.val.obj (op U)) :
    pure R M N U s (a • t) = a • pure R M N U s t := by
  simp only [pure, TensorProduct.tmul_smul]
  exact ((tensorPresheafUnit R M N).app (op U)).hom.map_smul a _

/-- Actual pure sections commute with restriction to every smaller open. -/
theorem pure_restrict {U V : TopologicalSpace.Opens T} (h : V ≤ U)
    (s : M.val.obj (op U)) (t : N.val.obj (op U)) :
    (tensor R M N).val.map (homOfLE h).op (pure R M N U s t) =
      pure R M N V (M.val.map (homOfLE h).op s) (N.val.map (homOfLE h).op t) := by
  exact (PresheafOfModules.naturality_apply (tensorPresheafUnit R M N)
    (homOfLE h).op (s ⊗ₜ[R.obj.obj (op U)] t)).symm

/-- The tensor left unit is adjoint to actual sectionwise scalar action. -/
theorem unitIso_adjunct :
    PresheafOfModules.sheafificationHomEquiv (𝟙 (scalarSheaf R).obj) (unitIso M).hom =
      (MonoidalCategory.leftUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)).hom := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)
  change A.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).map
      (MonoidalCategory.leftUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)).hom ≫
        A.counit.app M) = _
  rw [Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_symm_id]
  erw [Equiv.apply_symm_apply]
  exact Category.comp_id _

/-- The actual tensor left unit evaluates pure sections by scalar multiplication. -/
theorem unitIso_pure (U : TopologicalSpace.Opens T) (a : R.obj.obj (op U))
    (s : M.val.obj (op U)) :
    (unitIso M).hom.val.app (op U) (pure R (SheafOfModules.unit _) M U a s) = a • s := by
  exact congrArg (fun h ↦ h.app (op U) (a ⊗ₜ[R.obj.obj (op U)] s)) (unitIso_adjunct R M)

#print axioms pure_add_left
#print axioms pure_add_right
#print axioms pure_smul_left
#print axioms pure_smul_right
#print axioms pure_restrict
#print axioms unitIso_adjunct
#print axioms unitIso_pure
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
