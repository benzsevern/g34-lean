module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularFirstCyclesIso
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexTopology.Basis

@[expose] public section

/-! The actual rational singular first-cocycle identification on finite-type complex point spaces. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Actual rational zero-cochain classes modulo constants identify with actual singular one-cocycles on complex points.
Source: Bredon, Sheaf Theory, second edition, III.1; Bochnak, Coste, Roy, Real Algebraic Geometry, Theorem 9.2.1. -/
def complexPointFirstCyclesIso (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom] :
    (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).X₃ ≅
      Limits.kernel (singularCochainSheafCoboundary ℚ (TopCat.of (ComplexPoint X)) 1) := by
  letI := singularQuotientClosedOne_isIso (TopCat.of (ComplexPoint X))
    (HodgeLean.Foundations.ComplexTopology.finiteType_basis X)
  exact asIso (singularQuotientClosedOne (TopCat.of (ComplexPoint X)))

#print axioms complexPointFirstCyclesIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
