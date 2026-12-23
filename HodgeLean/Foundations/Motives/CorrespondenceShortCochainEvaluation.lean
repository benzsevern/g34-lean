module

public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.CochainCohomologyEquiv
public import HodgeLean.Foundations.Library.Singular.ProductModels

@[expose] public section

/-! # Original universal coefficients in the actual short-cochain presentation
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original short-cochain comparison retains exactly the original
universal-coefficient functional on actual singular homology.
Source: Hatcher, Algebraic Topology, §3.1, universal coefficients over a field. -/
theorem cohomologyEvaluation_shortCochain (X : TopCat.{0}) (n : ℕ)
    (β : ((rationalChains X).sc n).linearDual.homology) :
    cohomologyEquivDualHomology ℚ X n (cochainCohomologyEquiv ℚ X n β) =
      ((rationalChains X).sc n).linearDualHomologyEquiv β := by
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso (rationalChains X) n)).toLinearEquiv
  change ((rationalChains X).sc n).linearDualHomologyEquiv (E (E.symm β)) = _
  rw [LinearEquiv.apply_symm_apply]

end HodgeLean.Foundations.Motives
