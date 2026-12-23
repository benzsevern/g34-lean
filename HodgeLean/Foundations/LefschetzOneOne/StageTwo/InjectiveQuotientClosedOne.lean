module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveQuotientOneCochain

@[expose] public section

/-! The actual injective zero quotient takes values in the fixed first-cycle object. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual injective zero quotient has a canonical image in the kernel of the next fixed resolution differential.
Source: Weibel, An Introduction to Homological Algebra, §2.3. -/
def injectiveQuotientClosedOne (T : TopCat.{0}) :
    (injectiveZeroQuotientSequence T).X₃ ⟶ kernel
      ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex.d 1 2) := by
  refine kernel.lift _ (injectiveZeroQuotientToOne T) ?_
  haveI : Epi (injectiveZeroQuotientSequence T).g := by
    change Epi (cokernel.π
      ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι.f 0))
    infer_instance
  apply (cancel_epi (injectiveZeroQuotientSequence T).g).mp
  rw [comp_zero, ← Category.assoc, injectiveZeroQuotient_comp_one]
  exact (TopCat.Sheaf.ambientConstantInjectiveResolution T
    (AddCommGrpCat.of ℚ)).cocomplex.d_comp_d 0 1 2

/-- The actual kernel image retains the literal injective quotient cocycle.
Source: Mathlib kernel.lift_ι. -/
theorem injectiveQuotientClosedOne_ι (T : TopCat.{0}) :
    injectiveQuotientClosedOne T ≫ kernel.ι
        ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex.d 1 2) =
      injectiveZeroQuotientToOne T := kernel.lift_ι _ _ _

#print axioms injectiveQuotientClosedOne
#print axioms injectiveQuotientClosedOne_ι
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
