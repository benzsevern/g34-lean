module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawCycleSectionDifferential
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section

/-! Actual raw one-cycles as sections of the specified singular one-cocycle sheaf. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Send each actual raw singular one-cycle to its sheafified section in the fixed first-cocycle sheaf.
Source: Bredon, Sheaf Theory, III.1; Mathlib kernelComparison. -/
def rawCycleSheafSectionMap (T : TopCat.{0}) (U : Opens T) :
    (openRawSingularCochainComplex ℚ T U).cycles 1 ⟶
      (TopCat.Sheaf.supportEvaluation T U).obj
        (kernel (singularCochainSheafCoboundary ℚ T 1)) :=
  kernel.lift _
      ((openRawSingularCochainComplex ℚ T U).iCycles 1 ≫
        (openRawToSingularCochainSheafComplex ℚ T U).f 1)
      (rawCycleSheafification_differential T U) ≫
    (PreservesKernel.iso (TopCat.Sheaf.supportEvaluation T U)
      (singularCochainSheafCoboundary ℚ T 1)).inv

/-- The actual raw cycle section map retains exactly the specified raw-to-sheaf cochain map under kernel inclusion.
Source: Mathlib kernelComparison_comp_ι and kernel.lift_ι. -/
theorem rawCycleSheafSectionMap_ι (T : TopCat.{0}) (U : Opens T) :
    rawCycleSheafSectionMap T U ≫
        (TopCat.Sheaf.supportEvaluation T U).map
          (kernel.ι (singularCochainSheafCoboundary ℚ T 1)) =
      (openRawSingularCochainComplex ℚ T U).iCycles 1 ≫
        (openRawToSingularCochainSheafComplex ℚ T U).f 1 := by
  rw [rawCycleSheafSectionMap, Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

#print axioms rawCycleSheafSectionMap
#print axioms rawCycleSheafSectionMap_ι
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
