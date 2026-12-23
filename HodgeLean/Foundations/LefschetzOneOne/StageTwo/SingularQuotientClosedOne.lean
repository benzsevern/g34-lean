module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientOneCochain

@[expose] public section

/-! The actual zero-cochain quotient takes values in closed singular one-cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual rational zero-cochain quotient has a canonical closed one-cochain image.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def singularQuotientClosedOne (T : TopCat.{0}) :
    (singularZeroQuotientSequence T).X₃ ⟶ Limits.kernel (singularCochainSheafCoboundary ℚ T 1) := by
  refine Limits.kernel.lift _ (singularQuotientToOne T) ?_
  haveI : Epi (singularZeroQuotientSequence T).g := by
    change Epi (Limits.cokernel.π (constantsToSingularCochainZeroSheaf ℚ T))
    infer_instance
  apply (cancel_epi (singularZeroQuotientSequence T).g).mp
  rw [Limits.comp_zero, ← Category.assoc, singularZeroQuotient_comp_one]
  change (singularCochainSheafComplex ℚ T).d 0 1 ≫
    (singularCochainSheafComplex ℚ T).d 1 2 = 0
  exact (singularCochainSheafComplex ℚ T).d_comp_d 0 1 2

/-- The closed one-cochain image retains the specified singular cochain itself. -/
theorem singularQuotientClosedOne_ι (T : TopCat.{0}) :
    singularQuotientClosedOne T ≫ Limits.kernel.ι (singularCochainSheafCoboundary ℚ T 1) =
      singularQuotientToOne T :=
  Limits.kernel.lift_ι _ _ _

#print axioms singularQuotientClosedOne
#print axioms singularQuotientClosedOne_ι
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
