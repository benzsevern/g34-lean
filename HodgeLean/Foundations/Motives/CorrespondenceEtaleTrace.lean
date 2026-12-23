module

public import HodgeLean.Foundations.Motives.CorrespondenceEtaleCanonicalTransport

@[expose] public section

/-! # Trace transport for finite etale maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Pullback of an actual top cohomology class multiplies the retained trace
by the cardinality of a complex fibre of the finite etale map.
Source: Hatcher, Algebraic Topology, Proposition 2.30; Fulton,
Intersection Theory, second edition, §§1.7, 19.1. -/
theorem trace_homPullback_finite_etale
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    (y : ComplexPoint Y) (b : HQ Y (2 * n)) :
    trace X n (homPullback f (2 * n) b) =
      (Nat.card ((Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y))) : ℚ) *
        trace Y n b := by
  have hc : cupComparison X (2 * n) (homPullback f (2 * n) b) =
      cohomologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
        (cupComparison Y (2 * n) b) := by
    simp only [homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  rw [← (canonicalTopCycle_spec X n hX).2, hc,
    cohomologyEquivDualHomology_cohomologyMap,
    canonicalTopCycle_pushforward_finite_etale X Y n hX hY f y,
    map_smul, smul_eq_mul, (canonicalTopCycle_spec Y n hY).2]

#print axioms trace_homPullback_finite_etale
end HodgeLean.Foundations.Motives
