module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.Cochain
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-! The canonical rational constant-to-zero-cochain quotient sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual quotient of rational singular zero-cochains by the rational constant sheaf.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def singularZeroQuotientSequence (T : TopCat.{0}) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat T) :=
  ShortComplex.cokernelSequence (constantsToSingularCochainZeroSheaf ℚ T)

/-- The actual rational constant-to-zero-cochain quotient sequence is short exact. -/
theorem singularZeroQuotient_shortExact (T : TopCat.{0}) :
    (singularZeroQuotientSequence T).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (constantsToSingularCochainZeroSheaf_mono ℚ T) ?_
  change Epi (Limits.cokernel.π (constantsToSingularCochainZeroSheaf ℚ T))
  infer_instance

#print axioms singularZeroQuotient_shortExact
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
