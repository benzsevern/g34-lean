module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedExponentialSequence

@[expose] public section

/-! The integral Chern operation using checked exactness of the exponential sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Voisin's integral Chern class uses the negative of Lean's exponential boundary.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §7.1.3 and Theorem 11.33. -/
def checkedIntegralChernClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : analyticPicard X →+ H^2(X; ℤ) :=
  -(Sheaf.H.δ.{0} (checked_exponentialSequence X) 1 2 rfl)

#print axioms checkedIntegralChernClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
