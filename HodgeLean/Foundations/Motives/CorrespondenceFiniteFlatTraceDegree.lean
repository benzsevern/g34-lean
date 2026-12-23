module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatTraceLengths
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatFibreDegree

@[expose] public section

/-! # Finite flat top trace transport with the original generic residue degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Finite flat pullback multiplies the actual top trace by the original
generic residue-field degree, including ramified maps.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.7, 19.1. -/
theorem trace_homPullback_finite_flat_degree
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left]
    (y : ComplexPoint Y) (b : HQ Y (2 * n)) :
    trace X n (homPullback f (2 * n) b) =
      (a1p_degree f.left (genericPoint X.left) : ℚ) * trace Y n b := by
  rw [trace_homPullback_finite_flat_lengths X Y n hX hY f y b,
    finite_flat_point_quotient_length_sum_eq_generic_degree X Y n hX hY f y]

#print axioms trace_homPullback_finite_flat_degree
end HodgeLean.Foundations.Motives
