module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientOneCochain

@[expose] public section

/-! Injectivity of the actual rational zero-cochain quotient in singular one-cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- On a locally path-connected space, the actual quotient by constants injects into singular one-cochains.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem singularQuotientToOne_mono (T : TopCat.{0}) [LocallyPathConnectedSpace T] :
    Mono (singularQuotientToOne T) :=
  (constantsToSingularCochainSheafShortComplex_exact ℚ T).mono_cokernelDesc

#print axioms singularQuotientToOne_mono
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
