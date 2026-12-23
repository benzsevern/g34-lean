module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphIntersection
public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Chow action of proper graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Identity pushforward on the representative-based total quotient is the identity. -/
theorem push_id (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (a : a3i_ChowTotal X.left) : push X X (𝟙 X) a = a := by
  change cycleQuotient X.left (a1p_pushforward (𝟙 X.left) a.out) = a
  rw [a1p_pushforward_id]
  exact Quotient.out_eq a

/-- The moving Chow action of a proper graph is literal proper pushforward. -/
theorem chowAction_graph_eq_push (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (a : a3i_ChowTotal X.left) :
    chowAction X Y (cycleQuotient _ (a2_graphCorr f)) a = push X Y f a := by
  let p1 : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let p2 : gagam_product X Y ⟶ Y := CartesianMonoidalCategory.snd X Y
  letI : IsProper p2.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  let α := a.out
  have hp := intersect_graph_flatPullback X Y f α
  have hprod : a3i_chowMul (gagam_product X Y).left
      (flat (gagam_product X Y) X p1 a) (cycleQuotient _ (a2_graphCorr f)) =
      cycleQuotient _ (a1p_pushforward (a2_graph f).left α) := by
    rw [a3i_chowMul_comm (gagam_product X Y)]
    change a3i_chowMul (gagam_product X Y).left (QuotientAddGroup.mk (a2_graphCorr f))
      (QuotientAddGroup.mk (ccm3_flatPullback (a2g_fst X Y) α)) = _
    rw [a3i_chowMul_mk (gagam_product X Y) _ _ hp.1, hp.2]
    rfl
  change push (gagam_product X Y) Y p2
    (a3i_chowMul (gagam_product X Y).left
      (flat (gagam_product X Y) X p1 a) (cycleQuotient _ (a2_graphCorr f))) = _
  rw [hprod, push_cycleQuotient (X := gagam_product X Y) (Y := Y) p2]
  have hcomp : (a2_graph f).left ≫ p2.left = f.left := a2g_graph_snd f
  rw [← a1p_pushforward_comp]
  have heq := congrArg (cycleQuotient Y.left) (a2g_pushforward_congr hcomp α)
  have ea : cycleQuotient X.left α = a := Quotient.out_eq a
  have h := push_cycleQuotient f α
  rw [ea] at h
  exact heq.trans h.symm

/-- The diagonal acts identically on the entire total Chow quotient. -/
theorem chowAction_diagonal_eq (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (a : a3i_ChowTotal X.left) : chowAction X X (diagonal X) a = a :=
  (chowAction_graph_eq_push X X (𝟙 X) a).trans (push_id X a)

end HodgeLean.Foundations.Motives
