module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedChernBoundary
public import HodgeLean.Foundations.LefschetzOneOne.Sequence

@[expose] public section

/-! Rational coefficient transport of the checked normalized exponential boundary.
-/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Rationalization of the checked integral boundary by the literal coefficient morphism.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.32. -/
def checkedRationalChernClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : analyticPicard X →+ HQ X 2 :=
  (Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2).comp (checkedIntegralChernClass X)

/-- The two rational boundaries use the same short complex and coefficient morphism.
Source: Voisin I, Theorems 11.30–11.32. -/
theorem checkedRationalChernClass_eq (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    checkedRationalChernClass X = rationalChernClass X := by
  rfl

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : checkedRationalChernClass X 0 = 0 := map_zero _

#print axioms checkedRationalChernClass_eq
#print axioms checkedRationalChernClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
