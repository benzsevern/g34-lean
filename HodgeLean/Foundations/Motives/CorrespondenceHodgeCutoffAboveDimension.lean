module

public import HodgeLean.RealDefs.Filtration
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

@[expose] public section

/-! # Vanishing of the actual form cutoff above the complex dimension
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual holomorphic form cutoff is a zero complex above the complex dimension. -/
theorem hodgeFilteredDeRhamComplex_isZero_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p : ℤ) (hp : (TopologicalSpace.dim X.left : ℤ) < p) :
    IsZero (hodgeFilteredDeRhamComplex X p) := by
  change IsZero (Ω•(X).stupidTrunc (ComplexShape.embeddingUpIntGE p))
  rw [HomologicalComplex.isZero_stupidTrunc_iff]
  refine ⟨fun i => ?_⟩
  apply holomorphicDeRhamComplexInt_isZero_X_of_lt
  change (TopologicalSpace.dim X.left : ℤ) < p + (i : ℤ)
  omega

end HodgeLean.Foundations.Motives
