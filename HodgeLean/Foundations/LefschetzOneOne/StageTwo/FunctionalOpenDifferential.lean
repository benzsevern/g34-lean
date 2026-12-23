module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalOpenBoundary

@[expose] public section

/-! The actual open-cochain coordinate equivalence retains coboundaries. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The coefficient-valued integral functional coordinates commute with actual coboundaries. -/
theorem functionalOpenEquiv_coboundary (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (n : ℕ) (φ : OpenChains ℤ X U n →ₗ[ℤ] R) :
    functionalOpenEquiv R X U (n + 1)
      (φ.comp (((openSingularChainComplexFunctor ℤ X).obj U.unop).d (n + 1) n).hom) =
      (singularCochainCoboundary R X n).app U (functionalOpenEquiv R X U n φ) := by
  apply (singularCochainEquivSimplexFunction R X U (n + 1)).injective
  funext s
  change singularCochainToSimplexFunction R X U (n + 1) _ s =
    singularCochainToSimplexFunction R X U (n + 1) _ s
  rw [functionalOpenEquiv_eval, simplexFunction_coboundary]
  change φ (((openSingularChainComplexFunctor ℤ X).obj U.unop).d (n + 1) n
    (singularChainOfSimplex ℤ X U (n + 1) s)) = _
  rw [functional_boundary_eval]
  apply Finset.sum_congr rfl
  intro j _
  rw [functionalOpenEquiv_eval]

#print axioms functionalOpenEquiv_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
