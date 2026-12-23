module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphCanonicalCap
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationIndexedUniqueness

@[expose] public section

/-! # Actual graph realization by canonical cap and point-cylinder normalization
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual graph cycle class is the original adjoint integration of the
source unit, calculated through its canonical capped class.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem graph_cycleClass_eq_integration_unit (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (f : X ⟶ Y) :
    ccm3_cycleClass (gagam_product X Y) nY (a2_graphCorr f) =
      gysin (a2_graph f) nX (nY + nX) 0 nY (by omega) (by omega) (cupUnit X) := by
  let P := gagam_product X Y
  let G := a2_graph f
  have hP : dim P.left = nY + nX := by
    simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY
  have hG : homologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap G))
      (canonicalTopCycle X nX hX) =
      rationalCycleHomologyClass P (nY + nX) nY nX hP rfl (a2_graphCorr f) :=
    graphCappedClass_eq_canonical_pushforward X Y nX nY hX hY f
  apply integration_eq_of_pairing_indexed G nX (nY + nX) 0 nY nX hP
    (by omega) (by omega) rfl
  intro b
  change pairing P (nY + nX) nY nX rfl (ccm3_cycleClass P nY (a2_graphCorr f)) b =
    pairing X nX 0 nX (by omega) (cupUnit X) (homPullback G (2 * nX) b)
  have hc := canonicalTopCycle_cap_evaluation P (nY + nX) nY nX hP rfl
    (ccm3_cycleClass P nY (a2_graphCorr f)) b
  rw [← hc]
  change cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint P)) (2 * nX)
      (cupComparison P (2 * nX) b)
      (rationalCycleHomologyClass P (nY + nX) nY nX hP rfl (a2_graphCorr f)) = _
  rw [← hG, ← cohomologyEquivDualHomology_cohomologyMap]
  have hpull : cupComparison X (2 * nX) (homPullback G (2 * nX) b) =
      cohomologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap G))
        (cupComparison P (2 * nX) b) := by
    simp only [P, homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  rw [← hpull, (canonicalTopCycle_spec X nX hX).2]
  unfold pairing
  exact congrArg (trace X nX)
    ((cupProductOf X).one_cup (homPullback G (2 * nX) b)).symm

end HodgeLean.Foundations.Motives
