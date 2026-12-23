module

public import HodgeLean.Foundations.Motives.CorrespondenceFinitePointLengthDegree
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatPointDegree

@[expose] public section

/-! # Original generic degree as the total actual finite-flat fibre length
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicGeometry.SingularCycles HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Every actual complex fibre of a finite flat map has total unreduced point
quotient length equal to the original generic residue-field degree.
Source: Fulton, Intersection Theory, second edition, §§1.4, 1.7. -/
theorem finite_flat_point_quotient_length_sum_eq_generic_degree
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] (y : ComplexPoint Y) :
    (∑ᶠ x : (Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y)),
      ((pointFibreLength f.left x.val.underlying).toNat : ℚ)) =
      (a1p_degree f.left (genericPoint X.left) : ℚ) :=
  (finite_point_quotient_length_sum_eq_degree X Y f y).trans
    (finite_flat_point_cycle_degree X Y n hX hY f y)

#print axioms finite_flat_point_quotient_length_sum_eq_generic_degree
end HodgeLean.Foundations.Motives
