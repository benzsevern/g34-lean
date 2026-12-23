module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphCappedSupport
public import HodgeLean.Foundations.Motives.CorrespondenceGraphPointCylinderTrace
public import HodgeLean.Foundations.Motives.CorrespondenceTopCyclePointEvaluation
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Exact canonical graph cap from its original point-cylinder intersection
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original capped graph prime is the pushforward of the actual
canonical source top cycle, normalized by its multiplicity-one point cylinder.
Source: Fulton, Intersection Theory, §§8.3 and 19.1; Hatcher, §3.3. -/
theorem graphCappedClass_eq_canonical_pushforward (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (f : X ⟶ Y) :
    homologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap (a2_graph f)))
        (canonicalTopCycle X nX hX) =
      rationalCycleHomologyClass (gagam_product X Y) (nY + nX) nY nX
        (by simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY)
        rfl (a2_graphCorr f) := by
  let P := gagam_product X Y
  let G := a2_graph f
  let F : P ⟶ X := CartesianMonoidalCategory.fst X Y
  have hP : dim P.left = nY + nX := by
    simpa only [add_comm] using correspondence_product_dimension X Y nX nY hX hY
  obtain ⟨y, hy⟩ := graphCappedClass_supported X Y nX nY hX hY f
  letI : SmoothOfRelativeDimension nX X.hom := by
    rw [← hX]
    infer_instance
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X.left))
  have hcodim : Order.coheight x = nX :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := X.hom) x hx
  let b := cycleComponentSheafClass X x hcodim
  have hGF : G ≫ F = 𝟙 X := CartesianMonoidalCategory.lift_fst _ _
  have hcomp : homPullback G (2 * nX) (homPullback F (2 * nX) b) = b := by
    have h := congrArg (fun L => L b) (spec_homPullback_comp G F (2 * nX))
    rw [hGF, spec_homPullback_id, LinearMap.id_apply, LinearMap.comp_apply] at h
    exact h.symm
  have hc : cupComparison X (2 * nX) (homPullback G (2 * nX)
      (homPullback F (2 * nX) b)) =
      cohomologyMap ℚ (2 * nX) (TopCat.ofHom (Point.continuousMap G))
        (cupComparison P (2 * nX) (homPullback F (2 * nX) b)) := by
    simp only [P, homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have heval : cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * nX)
      (cupComparison X (2 * nX) b) y = 1 := by
    rw [← hcomp, hc, cohomologyEquivDualHomology_cohomologyMap, hy]
    change cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint P)) (2 * nX)
      (cupComparison P (2 * nX) (homPullback F (2 * nX) b))
      (complementaryCap P (nY + nX) nY nX rfl (canonicalTopCycle P (nY + nX) hP)
        (ccm3_cycleClass P nY (a2_graphCorr f))) = 1
    rw [canonicalTopCycle_cap_evaluation]
    exact graph_point_cylinder_trace X Y nX nY hX hY f x hcodim
  have heq := topCycle_eq_canonical_of_point_evaluation X nX hX x hcodim y heval
  rw [heq] at hy
  exact hy

end HodgeLean.Foundations.Motives
