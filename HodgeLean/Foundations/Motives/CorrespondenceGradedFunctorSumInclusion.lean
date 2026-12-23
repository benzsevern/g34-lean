module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedFunctorSum

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The graded coproduct comparison respects each literal summand inclusion. -/
theorem gradedFunctorSumIso_ι {C D : Type*} {I J : Type} [Category* C] [Category* D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{0, 0} F] (X : GradedObject I C) (p : I → J)
    [X.HasMap p] [GradedObject.HasMap (fun i => F.obj (X i)) p]
    (i : I) (j : J) (h : p i = j) :
    F.map (X.ιMapObj p i j h) ≫ (gradedFunctorSumIso F X p j).hom =
      GradedObject.ιMapObj (fun i => F.obj (X i)) p i j h := by
  apply (cancel_mono (gradedFunctorSumIso F X p j).inv).mp
  simp [gradedFunctorSumIso, GradedObject.ιMapObj, PreservesCoproduct.inv_hom]

  rw [← PreservesCoproduct.inv_hom, Iso.hom_inv_id, Category.comp_id]

end HodgeLean.Foundations.Motives
