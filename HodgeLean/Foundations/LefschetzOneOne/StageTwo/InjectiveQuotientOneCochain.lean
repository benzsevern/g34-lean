module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveZeroQuotientSequence

@[expose] public section

/-! The actual first cocycle map of the fixed injective quotient sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed injective resolution differential descends to its actual degree-zero quotient.
Source: Weibel, An Introduction to Homological Algebra, §2.3. -/
def injectiveZeroQuotientToOne (T : TopCat.{0}) :
    (injectiveZeroQuotientSequence T).X₃ ⟶
      (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex.X 1 :=
  cokernel.desc _ _
    (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι_f_zero_comp_complex_d

/-- The actual injective quotient cocycle retains the literal resolution differential.
Source: Weibel, An Introduction to Homological Algebra, §2.3; Mathlib cokernel.π_desc. -/
theorem injectiveZeroQuotient_comp_one (T : TopCat.{0}) :
    (injectiveZeroQuotientSequence T).g ≫ injectiveZeroQuotientToOne T =
      (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex.d 0 1 :=
  cokernel.π_desc _ _ _

#print axioms injectiveZeroQuotientToOne
#print axioms injectiveZeroQuotient_comp_one
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
