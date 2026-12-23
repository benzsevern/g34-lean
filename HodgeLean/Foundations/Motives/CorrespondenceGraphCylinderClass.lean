module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphPointCylinderTrace

@[expose] public section

/-! # Actual graph cylinder realization in every original prime codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Intersecting the original graph with a prime cylinder realizes exactly
the original coefficient-one graph image prime in every codimension.
Source: Fulton, Intersection Theory, §§8.3 and 19.1. -/
theorem graph_cylinder_cycleClass (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (p : ℕ) (x : X.left) (hx : Order.coheight x = p) :
    ccm3_cycleClass (gagam_product X Y) (nY + p)
      (Function.locallyFinsuppWithin.single ((a2_graph f).left x) (1 : ℚ)) =
      (cupProductOf (gagam_product X Y)).cup (by omega)
        (ccm3_cycleClass (gagam_product X Y) nY (a2_graphCorr f))
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * p) (cycleComponentSheafClass X x hx)) := by
  classical
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let G := a2_graph f
  let b : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single x 1
  haveI : Smooth F.left := by
    change Smooth (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  have hb : b ∈ a3i_codimCycles X.left ℚ p := a3m_single_mem_codimCycles X.left p x hx
  have hg : a2_graphCorr f ∈ a3i_codimCycles (gagam_product X Y).left ℚ nY :=
    a3m_single_mem_codimCycles (gagam_product X Y).left nY
      (G.left (genericPoint X.left)) (graph_point_coheight X Y nX nY hX hY f)
  have he := intersect_graph_flatPullback X Y f b
  have hcup := cycleClass_proper_intersection (gagam_product X Y) nY p
    (a2_graphCorr f) (ccm3_flatPullback F.left b) hg
    (flatPullback_mem_codimCycles F p b hb) he.1
  have hpull := ccm6_homPullback_cycleClass F p b hb
  have hpoint : ccm3_cycleClass X p b = cycleComponentSheafClass X x hx :=
    (cycleClass_single X p x hx 1).trans (one_smul _ _)
  rw [hpoint] at hpull
  have heq : a3i_intersect (gagam_product X Y).left (a2_graphCorr f)
      (ccm3_flatPullback F.left b) = a1p_pushforward G.left b := he.2
  have hdeg := (a2g_degree_eq_one_of_retraction G.left (a2g_fst X Y) (a2g_graph_fst f) x).1
  have hpush : a1p_pushforward G.left b =
      Function.locallyFinsuppWithin.single (G.left x) (1 : ℚ) := by
    dsimp only [b]
    rw [a1p_pushforward_single, hdeg, Nat.cast_one, mul_one]
  rw [hpull, ← hcup, heq, hpush]

end HodgeLean.Foundations.Motives
