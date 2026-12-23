module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularZeroQuotientSequence

@[expose] public section

/-! The actual first singular coboundary of a zero-cochain class modulo constants. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Singular coboundary descends to the actual quotient by rational constants.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def singularQuotientToOne (T : TopCat.{0}) :
    (singularZeroQuotientSequence T).X₃ ⟶ singularCochainSheaf ℚ T 1 :=
  Limits.cokernel.desc (constantsToSingularCochainZeroSheaf ℚ T)
    (singularCochainSheafCoboundary ℚ T 0)
    (constantsToSingularCochainZeroSheaf_comp_coboundary ℚ T)

/-- The descended morphism retains the literal singular coboundary of every zero-cochain. -/
theorem singularZeroQuotient_comp_one (T : TopCat.{0}) :
    (singularZeroQuotientSequence T).g ≫ singularQuotientToOne T =
      singularCochainSheafCoboundary ℚ T 0 :=
  Limits.cokernel.π_desc _ _ _

#print axioms singularQuotientToOne
#print axioms singularZeroQuotient_comp_one
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
