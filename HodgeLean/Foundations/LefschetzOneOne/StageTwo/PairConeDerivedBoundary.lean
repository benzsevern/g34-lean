module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PairConeTriangleBoundary
public import HodgeConjecture.Mathlib.Algebra.Homology.DerivedCategory.KInjectiveHom

@[expose] public section

/-! The actual derived triangle boundary in the fixed Hom-complex model. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed K-injective comparison sends the actual derived cone-triangle composition to its negative projection cocycle class.
Source: Mathlib CochainComplex.mappingCone.triangle; HodgeConjecture kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk. -/
theorem pairConeBoundaryCocycle_derived
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B I : CochainComplex C ℤ} [I.IsKInjective]
    (φ : A ⟶ B) {n : ℤ} (z : Cocycle A I n) :
    kInjectiveDerivedHomAddEquivCohomologyClass (mappingCone φ) I (n + 1)
      (ShiftedHom.map
        ((mappingCone.triangle φ).mor₃ ≫
          (Cocycle.equivHomShift.symm z)⟦(1 : ℤ)⟧' ≫
          (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) n 1 (n + 1) rfl).inv.app I)
        DerivedCategory.Q) =
      CohomologyClass.mk (pairConeBoundaryCocycle φ z) := by
  let f : mappingCone φ ⟶ I⟦n + 1⟧ := (mappingCone.triangle φ).mor₃ ≫
    (Cocycle.equivHomShift.symm z)⟦(1 : ℤ)⟧' ≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) n 1 (n + 1) rfl).inv.app I
  let E := kInjectiveDerivedHomAddEquivCohomologyClass (mappingCone φ) I (n + 1)
  have h : E (ShiftedHom.map f DerivedCategory.Q) =
      CohomologyClass.mk (Cocycle.equivHomShift f) := by
    apply E.symm.injective
    rw [E.symm_apply_apply, kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk,
      AddEquiv.symm_apply_apply]
  exact h.trans (congrArg CohomologyClass.mk (pairConeBoundaryCocycle_triangle φ z))

#print axioms pairConeBoundaryCocycle_derived
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
