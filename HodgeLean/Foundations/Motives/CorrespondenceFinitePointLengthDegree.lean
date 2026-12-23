module

public import HodgeLean.Foundations.Motives.CorrespondenceFinitePointFibreEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceFinitePointCycleLengthSum

@[expose] public section

/-! # Analytic point quotient lengths and the actual inverse-image cycle degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sum over actual complex fibre points retains exactly the degree of
the original unreduced inverse-image cycle, with every point quotient unchanged.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.5, 1.7. -/
theorem finite_point_quotient_length_sum_eq_degree
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] (y : ComplexPoint Y) :
    (∑ᶠ x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)),
      ((pointFibreLength f.left x.val.underlying).toNat : ℚ)) =
      AlgebraicCycle.degree X.hom (ccm3_flatPullbackPrime f.left y.underlying) := by
  rw [finite_point_cycle_degree_eq_stalk_length_sum X Y f y]
  let e := finitePointFibreEquivInverseIdeal X Y f y
  apply finsum_eq_of_bijective e e.bijective
  intro x
  have hx : (ccm3_inverseIdeal f.left y.underlying).subschemeι (e x) = x.val.underlying := rfl
  have h := pointFibreLength_eq_genericLength f.left y.underlying (e x) (by
    rw [hx]
    exact congrArg Point.underlying x.property)
  rw [hx] at h
  exact congrArg (fun a : ℕ∞ => (a.toNat : ℚ)) h

#print axioms finite_point_quotient_length_sum_eq_degree
end HodgeLean.Foundations.Motives
