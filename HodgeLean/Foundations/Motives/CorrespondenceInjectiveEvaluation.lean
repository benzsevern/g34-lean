module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveEvaluationExact
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Every value of an injective additive diagram is injective. -/
theorem injectiveAdditiveDiagram_evaluation (C : Type) [SmallCategory C]
    (F : C ⥤ AddCommGrpCat.{0}) [Injective F] (c : C) : Injective (F.obj c) := by
  letI := additiveEvaluationLeftAdjoint_preservesMonomorphisms C c
  exact Injective.injective_of_adjoint (evaluationAdjunctionRight (C := C) AddCommGrpCat.{0} c) F

end HodgeLean.Foundations.Motives
