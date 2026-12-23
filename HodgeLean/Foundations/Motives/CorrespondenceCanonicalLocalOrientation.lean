module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsolutePointFieldComparison
public import HodgeLean.Foundations.Motives.CorrespondencePointOrientationDetection

@[expose] public section

/-! # Exact complex local orientations of the canonical top cycle
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The trace-normalized canonical top cycle has exactly the original complex
local orientation at every actual analytic point.
Source: Hatcher, Algebraic Topology, Theorem 3.26; Borel--Haefliger (1961), §2. -/
theorem canonicalTopCycle_localOrientation (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (y : ComplexPoint X) :
    letI : SmoothOfRelativeDimension n X.hom := by rw [← hX]; infer_instance
    localOrientation (TopCat.of (ComplexPoint X)) (2 * n) (canonicalTopCycle X n hX) y =
      complexLocalOrientation X n y := by
  letI : SmoothOfRelativeDimension n X.hom := by rw [← hX]; infer_instance
  letI := complexPointsPreconnected.preconnected X
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, _, hxc⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.left))
  have hx : Order.coheight x = n :=
    SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed (f := X.hom) x hxc
  have he : cupComparison X (2 * n) (cycleComponentSheafClass X x hx) =
      absolutePointCoclass X n y := by
    let (U : Opens (ComplexPoint X)) : ParacompactSpace U := openParacompactSpace X U
    apply (spec_singularToFieldCohomology_bijective ℚ X (2 * n)).injective
    rw [singularToFieldCohomology_cupComparison]
    exact (absolutePointCoclass_field_comparison X n x hx y).symm
  apply point_orientation_eq_of_coclass_evaluation X n y
  calc
    analyticPointLocalCoclassDual X n y
        (localOrientation (TopCat.of (ComplexPoint X)) (2 * n) (canonicalTopCycle X n hX) y) =
        cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
          (absolutePointCoclass X n y) (canonicalTopCycle X n hX) :=
      (absolutePointCoclass_evaluation X n y (canonicalTopCycle X n hX)).symm
    _ = cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
        (cupComparison X (2 * n) (cycleComponentSheafClass X x hx))
          (canonicalTopCycle X n hX) := congrArg
      (fun a => cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * n)
        a (canonicalTopCycle X n hX)) he.symm
    _ = trace X n (cycleComponentSheafClass X x hx) :=
      (canonicalTopCycle_spec X n hX).2 _
    _ = 1 := trace_point_normalization X n hX x hx

#print axioms canonicalTopCycle_localOrientation
end HodgeLean.Foundations.Motives
