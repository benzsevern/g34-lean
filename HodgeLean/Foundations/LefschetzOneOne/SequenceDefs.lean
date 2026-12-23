module

public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs

@[expose] public section

/-! # The integral inclusion for the exponential sequence

The integral sheaf is the same constant sheaf used by the project's cohomology.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Include locally constant integers as holomorphic functions, using the constant-sheaf adjunction.
Source: Voisin I, Theorem 11.30, the exponential sequence. -/
def integerInclusion (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] :
    𝓒(TopCat.of (ComplexPoint X); ℤ) ⟶ holomorphicSheaf X :=
  ((constantSheafAdj _ AddCommGrpCat Limits.isTerminalTop).homEquiv _ _).symm
    (AddCommGrpCat.ofHom
      (Int.castAddHom ((f4_analytification X).atlas.holSubring Set.univ)))

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (x : ComplexPoint X) :
    ((Int.castAddHom ((f4_analytification X).atlas.holSubring Set.univ)) 1).1
      ⟨x, Set.mem_univ x⟩ = (1 : ℂ) := by simp

end HodgeLean.Foundations.LefschetzOneOne
