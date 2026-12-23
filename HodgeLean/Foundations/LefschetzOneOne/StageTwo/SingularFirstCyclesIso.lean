module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientClosedEpimorphism
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientMonomorphism

@[expose] public section

/-! Actual rational singular one-cocycles are zero-cochain classes modulo constants. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- On a contractible open basis, the actual rational zero-cochain quotient is the actual first cocycle sheaf.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem singularQuotientClosedOne_isIso (T : TopCat.{0})
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    IsIso (singularQuotientClosedOne T) := by
  letI : LocallyPathConnectedSpace T := locallyPathConnectedSpace_of_contractibleOpenBasis hT
  letI : Mono (singularQuotientToOne T) := singularQuotientToOne_mono T
  haveI : Mono (singularQuotientClosedOne T ≫
      Limits.kernel.ι (singularCochainSheafCoboundary ℚ T 1)) := by
    rw [singularQuotientClosedOne_ι]
    infer_instance
  haveI : Mono (singularQuotientClosedOne T) := mono_of_mono _
    (Limits.kernel.ι (singularCochainSheafCoboundary ℚ T 1))
  haveI : Epi (singularQuotientClosedOne T) := singularQuotientClosedOne_epi T hT
  exact isIso_of_mono_of_epi _

#print axioms singularQuotientClosedOne_isIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
