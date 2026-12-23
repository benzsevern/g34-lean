module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
public import HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterion

/-! # Check of the S1-L2 target text against the Artinian lifting criterion

Imports only `ThetaModuliSmoothDefs` (statements, no bodies) and `ArtinianLiftingCriterion` (no proof).
`formallySmooth_stalkMap_of_forall_small_lift_target_check` proves
`ThetaModuliSmooth.formallySmooth_stalkMap_of_forall_small_lift_target` (the amended text with `[Nontrivial T]`) by
`ArtinianLiftingCriterion.formallySmooth_stalkMap_of_forall_small_lift`: the two statements agree, and the target has a
body with no open inputs in a module that merges. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterionTargetChecks

/-- The statement `formallySmooth_stalkMap_of_forall_small_lift_target` holds, by the Artinian lifting criterion.
Source: `ArtinianLiftingCriterion.formallySmooth_stalkMap_of_forall_small_lift`; Sernesi, *Deformations of Algebraic
Schemes*, Grundlehren 334 (2006), Prop. 2.2.5(i), Thm. C.4 and Prop. C.6 (citation not checked against the text). -/
theorem formallySmooth_stalkMap_of_forall_small_lift_target_check :
    ThetaModuliSmooth.formallySmooth_stalkMap_of_forall_small_lift_target := by
  intro X f _ x hx h
  exact ArtinianLiftingCriterion.formallySmooth_stalkMap_of_forall_small_lift f x hx h

end HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterionTargetChecks

#print axioms HodgeLean.Foundations.Library.Families.ArtinianLiftingCriterionTargetChecks.formallySmooth_stalkMap_of_forall_small_lift_target_check
