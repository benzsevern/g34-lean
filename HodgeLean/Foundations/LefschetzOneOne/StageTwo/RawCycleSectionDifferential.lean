module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass

@[expose] public section

/-! Actual raw singular cycles under the specified cochain sheafification map. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Sheafification sends actual raw singular one-cycles to sections annihilated by the specified singular sheaf differential.
Source: Bredon, Sheaf Theory, III.1; HodgeConjecture openRawToSingularCochainSheafComplex. -/
theorem rawCycleSheafification_differential (T : TopCat.{0}) (U : Opens T) :
    ((openRawSingularCochainComplex ℚ T U).iCycles 1 ≫
      (openRawToSingularCochainSheafComplex ℚ T U).f 1) ≫
      (TopCat.Sheaf.supportEvaluation T U).map (singularCochainSheafCoboundary ℚ T 1) = 0 := by
  let K := openRawSingularCochainComplex ℚ T U
  let L := openSingularCochainSheafComplex ℚ T U
  let φ := openRawToSingularCochainSheafComplex ℚ T U
  change (K.iCycles 1 ≫ φ.f 1) ≫ L.d 1 2 = 0
  rw [Category.assoc, φ.comm 1 2, ← Category.assoc, K.iCycles_d 1 2, zero_comp]

#print axioms rawCycleSheafification_differential
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
