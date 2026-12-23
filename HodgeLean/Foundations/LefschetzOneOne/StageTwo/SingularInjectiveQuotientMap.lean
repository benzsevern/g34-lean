module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveZeroQuotientSequence

@[expose] public section

/-! The fixed comparison on actual degree-zero quotient extensions. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual fixed singular-to-injective comparison induces a map of zero-cochain quotient extensions, equal to the identity on rational constants.
Source: Bredon, Sheaf Theory, III.1; Weibel, An Introduction to Homological Algebra, §3.4. -/
def singularInjectiveZeroQuotientMap (T : TopCat.{0})
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    singularZeroQuotientSequence T ⟶ injectiveZeroQuotientSequence T where
  τ₁ := 𝟙 _
  τ₂ := (singularToConstantInjectiveResolution T hT).f 0
  τ₃ := cokernel.map _ _ (𝟙 _) ((singularToConstantInjectiveResolution T hT).f 0)
    (by simpa only [Category.id_comp] using singularToInjective_zero_constants T hT)
  comm₁₂ := by
    rw [Category.id_comp]
    exact (singularToInjective_zero_constants T hT).symm
  comm₂₃ := by
    dsimp [singularZeroQuotientSequence, injectiveZeroQuotientSequence,
      ShortComplex.cokernelSequence, cokernel.map]
    rw [cokernel.π_desc]

#print axioms singularInjectiveZeroQuotientMap
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
