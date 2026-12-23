module

public import HodgeLean.Foundations.Motives.CorrespondenceSmoothActionRealization
public import HodgeLean.Foundations.Motives.CorrespondenceGraphCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceTransposeAction

@[expose] public section

/-! # Flat realization through transposed graph actions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Graded prerequisite `flat_pullback_realization` for correspondence actions and composition.
Source: Fulton §§1.7, 19.1. -/
theorem flat_pullback_realization_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hpX : p ≤ nX) (hpY : p ≤ nY)
    (f : X ⟶ Y) [Flat f.left] (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (p : ℤ)) :
    flat X Y f a ∈ chowPiece X.left (p : ℤ) ∧
    realize X p (flat X Y f a) = homPullback f (2 * p) (realize Y p a) := by
  constructor
  · exact flat_mem_piece f p a ha
  · have hact := action_realization_via_smooth_projection Y X nY nX p p nY
      hY hX hpX (by omega) (cycleQuotient _ (a2_transpose (a2_graphCorr f)))
      (tgraph_mem_piece X Y nX nY hX hY f) a ha
    rw [chowAction_tgraph_eq_flat X Y f a] at hact
    exact hact.2.trans (cohomAction_tgraph X Y nX nY hX hY f p hpX (realize Y p a))

example := flat_pullback_realization_example

end HodgeLean.Foundations.Motives
