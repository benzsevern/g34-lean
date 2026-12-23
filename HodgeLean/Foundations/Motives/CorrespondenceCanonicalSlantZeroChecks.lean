module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSlantTraceZeroComparison
public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Nonzero curve-point normalization for canonical slant

The scale mutation doubles the actual output class.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual product of a curve-point class and the point unit has canonical slant equal
to the original nonzero unit class, and doubling that output changes it. -/
theorem canonical_slant_zero_curve_point_scale_mutation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hX : TopologicalSpace.dim X.left = 1) (z : X.left) (hz : Order.coheight z = 1) :
    let a := cycleComponentSheafClass X z hz
    let b := HodgeLean.Foundations.Singular.unit (R := ℚ) (TopCat.of PUnit)
    let c := cup (TopCat.of (ComplexPoint X × PUnit)) rfl
      (cohomologyMap ℚ 2 (productFirst (TopCat.of (ComplexPoint X))
        (TopCat.of PUnit)) (cupComparison X 2 a))
      (cohomologyMap ℚ 0 (productSecond (TopCat.of (ComplexPoint X))
        (TopCat.of PUnit)) b)
    canonicalAbsoluteProductSlantZero X 1 hX (by omega)
        (TopCat.of PUnit) c = b ∧
      canonicalAbsoluteProductSlantZero X 1 hX (by omega)
        (TopCat.of PUnit) c ≠ (2 : ℚ) • b := by
  dsimp only
  have ht := trace_point_normalization X 1 hX z hz
  have heval := canonicalAbsoluteProductSlantZero_projection_cup X 1 hX (by omega)
    (TopCat.of PUnit) (cycleComponentSheafClass X z hz)
    (HodgeLean.Foundations.Singular.unit (R := ℚ) (TopCat.of PUnit))
  rw [ht, one_smul] at heval
  refine ⟨heval, ?_⟩
  rw [heval]
  intro h
  have h' := congrArg (pointCohomologyZeroEquiv (R := ℚ)) h
  simp only [map_smul] at h'
  have hu := pointCohomologyZeroEquiv_smul_unit (R := ℚ) (1 : ℚ)
  simp only [one_smul] at hu
  rw [hu] at h'
  norm_num at h'

end HodgeLean.Foundations.Motives
