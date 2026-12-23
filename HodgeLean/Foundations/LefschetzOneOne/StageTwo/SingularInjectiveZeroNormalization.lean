module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularZeroQuotientSequence
public import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularFlasqueModel

@[expose] public section

/-! Degree-zero normalization of the fixed singular-to-injective comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual degree-zero singular-to-injective map retains the fixed rational constant augmentation.
Source: Bredon, Sheaf Theory, III.1; HodgeConjecture constants_comp_singularToConstantInjectiveResolution. -/
theorem singularToInjective_zero_constants (T : TopCat.{0})
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    constantsToSingularCochainZeroSheaf ℚ T ≫
        (singularToConstantInjectiveResolution T hT).f 0 =
      (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι.f 0 := by
  have h := congrArg (fun m => m.f 0)
    (constants_comp_singularToConstantInjectiveResolution T hT)
  exact h

#print axioms singularToInjective_zero_constants
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
