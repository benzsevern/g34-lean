module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatPointContribution
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreWeightedTransport

@[expose] public section

/-! # Canonical top-cycle transport with unreduced finite fibre lengths
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite flat pushforward of the original canonical top cycle retains the
sum of the actual unreduced source-stalk quotient lengths over any complex fibre.
Source: Fulton, Intersection Theory, second edition, §§1.7, 19.1; Hatcher, Proposition 2.30. -/
theorem canonicalTopCycle_pushforward_finite_flat_lengths
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (y : ComplexPoint Y) :
    homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
      (canonicalTopCycle X n hX) =
      (∑ᶠ x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)),
        ((pointFibreLength f.left x.val.underlying).toNat : ℚ)) •
          canonicalTopCycle Y n hY := by
  have hfinite := HodgeLean.Foundations.Program.s2e_c11_finite_point_fibres X Y f y
  letI := hfinite.fintype
  rw [finsum_eq_sum_of_fintype]
  apply canonicalTopCycle_pushforward_of_finite_fibre_multiplicities X Y n hX hY f y
  rintro ⟨x, hx⟩
  change Point.map f x = y at hx
  subst y
  exact finite_flat_canonical_contribution_pointLength X Y n f x

#print axioms canonicalTopCycle_pushforward_finite_flat_lengths
end HodgeLean.Foundations.Motives
