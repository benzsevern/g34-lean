module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedFunctorSumInclusion

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- The inverse graded coproduct comparison sends each summand to its functorial inclusion. -/
theorem gradedFunctorSumIso_ι_inv {C D : Type*} {I J : Type} [Category* C] [Category* D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{0, 0} F] (X : GradedObject I C) (p : I → J)
    [X.HasMap p] [GradedObject.HasMap (fun i => F.obj (X i)) p]
    (i : I) (j : J) (h : p i = j) :
    GradedObject.ιMapObj (fun i => F.obj (X i)) p i j h ≫
      (gradedFunctorSumIso F X p j).inv = F.map (X.ιMapObj p i j h) := by
  rw [← gradedFunctorSumIso_ι F X p i j h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end HodgeLean.Foundations.Motives
