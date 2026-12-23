module

public import HodgeLean.Adapters.NormalConeB4aDefs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Continuous evaluation points of the actual polynomial parameter line
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The evaluation point of the polynomial affine line, as a complex point.
Source: Mathlib `Polynomial.aeval` and upstream `ComplexPoint.affineSpecHomeomorph`. -/
def complexLineEvaluationPoint (c : ℂ) : ComplexPoint (Over.mk (a3b2_lineToBase ℂ)) :=
  (affineSpecHomeomorph (Polynomial ℂ)).symm (Polynomial.aeval c)

/-- Evaluation points vary continuously in their complex parameter. -/
theorem continuous_complexLineEvaluationPoint : Continuous complexLineEvaluationPoint := by
  apply (affineSpecHomeomorph (Polynomial ℂ)).symm.continuous.comp
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro P
  exact P.continuous

/-- The evaluation point retains its literal scheme morphism. -/
theorem complexLineEvaluationPoint_left (c : ℂ) :
    (complexLineEvaluationPoint c).left = a3b2_point ℂ c := rfl

#print axioms complexLineEvaluationPoint_left
#print axioms continuous_complexLineEvaluationPoint
end HodgeLean.Foundations.Motives
