module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphIntersection
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionAssembly
public import HodgeLean.Foundations.Motives.CorrespondenceFlatGrading
public import HodgeLean.Adapters.CycleClassPullbackSpan
public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Exact graph normalization by the original point cylinder
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original graph class pairs with a source point cylinder with trace
one, calculated from its actual reduced multiplicity-one intersection.
Source: Fulton, Intersection Theory, §§8.3 and 19.1. -/
theorem graph_point_cylinder_trace (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (x : X.left) (hx : Order.coheight x = nX) :
    trace (gagam_product X Y) (nY + nX)
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (ccm3_cycleClass (gagam_product X Y) nY (a2_graphCorr f))
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * nX)
          (cycleComponentSheafClass X x hx))) = 1 := by
  classical
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let G := a2_graph f
  let b : AlgebraicCycle X.left ℚ := Function.locallyFinsuppWithin.single x 1
  haveI : Smooth F.left := by
    change Smooth (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  have hb : b ∈ a3i_codimCycles X.left ℚ nX :=
    a3m_single_mem_codimCycles X.left nX x hx
  have hg : a2_graphCorr f ∈ a3i_codimCycles (gagam_product X Y).left ℚ nY :=
    a3m_single_mem_codimCycles (gagam_product X Y).left nY
      (G.left (genericPoint X.left)) (graph_point_coheight X Y nX nY hX hY f)
  have he := intersect_graph_flatPullback X Y f b
  have hcup := cycleClass_proper_intersection (gagam_product X Y) nY nX
    (a2_graphCorr f) (ccm3_flatPullback F.left b) hg
    (flatPullback_mem_codimCycles F nX b hb) he.1
  have hpull := ccm6_homPullback_cycleClass F nX b hb
  have hpoint : ccm3_cycleClass X nX b = cycleComponentSheafClass X x hx := by
    exact (cycleClass_single X nX x hx 1).trans (one_smul _ _)
  rw [hpoint] at hpull
  have heq : a3i_intersect (gagam_product X Y).left (a2_graphCorr f)
      (ccm3_flatPullback F.left b) = a1p_pushforward G.left b := he.2
  rw [hpull, ← hcup, heq]
  have hdeg := (a2g_degree_eq_one_of_retraction G.left (a2g_fst X Y)
    (a2g_graph_fst f) x).1
  have hpush : a1p_pushforward G.left b =
      Function.locallyFinsuppWithin.single (G.left x) (1 : ℚ) := by
    dsimp only [b]
    rw [a1p_pushforward_single, hdeg, Nat.cast_one, mul_one]
  rw [hpush, cycleClass_single _ (nY + nX) (G.left x)
    (by simpa only [G, hx, Nat.cast_add, add_comm] using graph_coheight_apply X Y nX nY hX hY f x) 1,
    one_smul]
  exact trace_point_normalization _ (nY + nX)
    (by simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY) _ _

end HodgeLean.Foundations.Motives
