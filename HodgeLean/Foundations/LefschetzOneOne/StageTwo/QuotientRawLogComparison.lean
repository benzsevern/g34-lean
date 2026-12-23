module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawLogSheafComparison
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitSingularQuotientComparison

@[expose] public section

/-! The literal raw logarithmic cochain of the specified singular quotient unit class. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual rational logarithmic quotient class retains the sheafification of the literal raw path-increment cochain.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem unitRationalQuotient_comp_rawLog (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    unitRationalQuotient X ≫ singularQuotientToOne (TopCat.of (ComplexPoint X)) =
      unitLogarithmicRawSheaf X :=
  (unitRationalQuotient_comp_one X).trans (unitLogarithmicRawSheaf_eq X).symm

#print axioms unitRationalQuotient_comp_rawLog
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
