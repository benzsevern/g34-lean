module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingDual

@[expose] public section

/-! # Evaluation in a chart

On an open contained in one chart, evaluation is ordinary multiplication.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {c : Cocycle X} {V : X.Opens}

/-- Evaluation agrees with multiplication in any frame containing the open. -/
theorem evaluation_coordinate (i : c.I) (h : V ≤ c.opens i)
    (s : Matching c V) (t : Matching c.dual V) :
    evaluation s t = coordinate i h s * coordinate (c := c.dual) i h t := by
  have hh := congrArg (fun a => X.presheaf.map (homOfLE (le_inf le_rfl h)).op a)
    (evaluation_chart s t i)
  rw [map_mul] at hh
  dsimp [coordinate]
  have hid (a : Γ(X, V)) :
      X.presheaf.map (homOfLE (le_inf le_rfl h)).op
        (X.presheaf.map (homOfLE inf_le_left).op a) = a := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    change X.presheaf.map (𝟙 _) a = a
    simp
  rw [hid] at hh
  exact hh

/-- The tensor coordinate equivalence on a chart. -/
def chartTensorEquiv (i : c.I) (h : V ≤ c.opens i) :
    Matching c V ⊗[Γ(X, V)] Matching c.dual V ≃ₗ[Γ(X, V)] Γ(X, V) :=
  TensorProduct.congr (coordinateEquiv i h) (coordinateEquiv (c := c.dual) i h) ≪≫ₗ
    TensorProduct.lid Γ(X, V) Γ(X, V)

/-- The lifted evaluation equals the tensor coordinate equivalence. -/
theorem lift_evaluation_eq (i : c.I) (h : V ≤ c.opens i) :
    TensorProduct.lift (evaluationLinear c V) = (chartTensorEquiv i h).toLinearMap := by
  ext s t
  exact evaluation_coordinate i h s t

/-- Evaluation on the sectionwise tensor is bijective on any chart open. -/
theorem lift_evaluation_bijective (i : c.I) (h : V ≤ c.opens i) :
    Function.Bijective (TensorProduct.lift (evaluationLinear c V)) := by
  rw [lift_evaluation_eq i h]
  exact (chartTensorEquiv i h).bijective

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
