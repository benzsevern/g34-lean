module

public import HodgeLean.Foundations.LefschetzOneOne.SequenceProofs

@[expose] public section

/-! # The exponential sequence and its connecting map

The first Chern operation uses Voisin's sign for the exponential boundary.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The integral inclusion and the normalized exponential give the analytic exponential sequence.
Source: Voisin I, Theorem 11.30; Griffiths--Harris, pp. 161–163. -/
theorem exponentialSequence (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ h : integerInclusion X ≫ exponential X = 0,
      (ShortComplex.mk (integerInclusion X) (exponential X) h).ShortExact :=
  exponentialSequence_aux X

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (f : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))
    (x : U) : ((expUnit X U f).val.1 x) ≠ 0 := Complex.exp_ne_zero _

/-- The first integral Chern class uses the negative of Lean's exponential boundary.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I (2002), §7.1.3 and Theorem 11.33. -/
def integralChernClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : analyticPicard X →+ H^2(X; ℤ) :=
  -(Sheaf.H.δ.{0} (exponentialSequence X).choose_spec 1 2 rfl)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : integralChernClass X 0 = 0 := map_zero _

/-- Rationalization of the integral Chern class through the constant-sheaf coefficient map.
Source: Voisin I, Theorem 11.32. -/
def rationalChernClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : analyticPicard X →+ HQ X 2 :=
  (Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2).comp (integralChernClass X)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : rationalChernClass X 0 = 0 := map_zero _

end HodgeLean.Foundations.LefschetzOneOne
