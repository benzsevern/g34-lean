module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialLocalSurjectivity

@[expose] public section

/-! The actual epimorphism in the fixed normalized analytic exponential sequence. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Actual local logarithms make the fixed normalized exponential an epimorphism of sheaves.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem exponential_epi (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : Epi (exponential X) :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi (exponential X)).mp (exponential_locallySurjective X)

#print axioms exponential_epi
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
