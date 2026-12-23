module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.QuotientSectionMonomorphism
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitLogarithmicCycles

@[expose] public section

/-! The actual raw logarithmic cycle as its specified singular quotient section. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw logarithmic cycle maps to the literal specified quotient section of the holomorphic unit.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem logarithmicRawOneCycle_quotientSection (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (U : Opens (ComplexPoint X))
    (a : (unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing).obj.obj
      (Opposite.op U)) :
    rawCycleQuotientSectionMap X U
      (logarithmicRawOneCycle (TopCat.of (ComplexPoint X)) U
        (holomorphicUnitContinuous X U a.toMul)) =
      (unitRationalQuotient X).hom.app (Opposite.op U) a := by
  let T := TopCat.of (ComplexPoint X)
  let E := TopCat.Sheaf.supportEvaluation T U
  apply (AddCommGrpCat.mono_iff_injective (E.map (singularQuotientToOne T))).mp
    (singularQuotientToOne_sections_mono X U)
  have h := congrArg (fun m => m (logarithmicRawOneCycle T U
    (holomorphicUnitContinuous X U a.toMul))) (rawCycleQuotientSectionMap_one X U)
  change E.map (singularQuotientToOne T) (rawCycleQuotientSectionMap X U
    (logarithmicRawOneCycle T U (holomorphicUnitContinuous X U a.toMul))) =
      (openRawToSingularCochainSheafComplex ℚ T U).f 1
        ((openRawSingularCochainComplex ℚ T U).iCycles 1
          (logarithmicRawOneCycle T U (holomorphicUnitContinuous X U a.toMul))) at h
  rw [logarithmicRawOneCycle_ι] at h
  have hq := congrArg (fun m => m.hom.app (Opposite.op U) a)
    (unitRationalQuotient_comp_rawLog X)
  change E.map (singularQuotientToOne T) ((unitRationalQuotient X).hom.app
    (Opposite.op U) a) = (openRawToSingularCochainSheafComplex ℚ T U).f 1
      (logarithmicRawOneCochain T U (holomorphicUnitContinuous X U a.toMul)) at hq
  exact h.trans hq.symm

#print axioms logarithmicRawOneCycle_quotientSection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
