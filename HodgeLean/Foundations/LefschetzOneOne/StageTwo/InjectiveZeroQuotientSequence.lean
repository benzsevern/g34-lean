module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularInjectiveZeroNormalization

@[expose] public section

/-! The actual first quotient sequence of the fixed rational injective resolution. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed rational constant augmentation into degree zero, followed by its actual cokernel.
Source: Weibel, An Introduction to Homological Algebra, §2.3; Bredon, Sheaf Theory, III.1. -/
def injectiveZeroQuotientSequence (T : TopCat.{0}) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat T) :=
  ShortComplex.cokernelSequence
    ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι.f 0)

/-- The actual degree-zero quotient of the fixed injective resolution is short exact.
Source: Weibel, An Introduction to Homological Algebra, §2.3. -/
theorem injectiveZeroQuotient_shortExact (T : TopCat.{0}) :
    (injectiveZeroQuotientSequence T).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) ?_ ?_
  · change Mono ((TopCat.Sheaf.ambientConstantInjectiveResolution T
      (AddCommGrpCat.of ℚ)).ι.f 0)
    infer_instance
  · change Epi (CategoryTheory.Limits.cokernel.π
      ((TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι.f 0))
    infer_instance

#print axioms injectiveZeroQuotientSequence
#print axioms injectiveZeroQuotient_shortExact
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
