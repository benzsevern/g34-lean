module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedExponentialSequence
public import HodgeLean.Foundations.LefschetzOneOne.SequenceDefs

@[expose] public section

/-! # Exactness of the analytic exponential sequence

The morphisms are fixed before exactness is requested.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The normalized exponential morphism fits into the integral short exact sequence.
Source: Voisin I, Theorem 11.30; Griffiths--Harris, pp. 161–163. -/
theorem exponentialSequence_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ h : integerInclusion X ≫ exponential X = 0,
      (ShortComplex.mk (integerInclusion X) (exponential X) h).ShortExact := by
  exact ⟨StageTwo.integerInclusion_exponential_zero X, StageTwo.checked_exponentialSequence X⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (f : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))
    (x : U) : ((expUnit X U f).val.1 x) ≠ 0 := Complex.exp_ne_zero _

end HodgeLean.Foundations.LefschetzOneOne
