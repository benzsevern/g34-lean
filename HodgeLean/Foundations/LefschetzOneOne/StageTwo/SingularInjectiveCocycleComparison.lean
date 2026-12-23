module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularInjectiveQuotientMap
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveQuotientOneCochain
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientOneCochain

@[expose] public section

/-! Actual quotient cocycles under the fixed injective comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual induced quotient map retains exactly the degree-one cocycle of the fixed singular-to-injective comparison.
Source: Bredon, Sheaf Theory, III.1; Weibel, An Introduction to Homological Algebra, §2.3. -/
theorem singularInjectiveQuotient_comp_one (T : TopCat.{0})
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    (singularInjectiveZeroQuotientMap T hT).τ₃ ≫ injectiveZeroQuotientToOne T =
      singularQuotientToOne T ≫ (singularToConstantInjectiveResolution T hT).f 1 := by
  haveI : Epi (singularZeroQuotientSequence T).g := by
    change Epi (cokernel.π (constantsToSingularCochainZeroSheaf ℚ T))
    infer_instance
  apply (cancel_epi (singularZeroQuotientSequence T).g).mp
  rw [← Category.assoc, ← (singularInjectiveZeroQuotientMap T hT).comm₂₃,
    Category.assoc, injectiveZeroQuotient_comp_one, ← Category.assoc,
    singularZeroQuotient_comp_one]
  exact (singularToConstantInjectiveResolution T hT).comm 0 1

#print axioms singularInjectiveQuotient_comp_one
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
