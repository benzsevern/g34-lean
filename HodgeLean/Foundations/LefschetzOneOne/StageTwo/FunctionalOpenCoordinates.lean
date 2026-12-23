module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSimplexBasis
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularPresheafCoefficients

@[expose] public section

/-! Coordinates identify coefficient-valued integral functionals with actual open cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral functionals and actual cochains are identified by their values on each simplex. -/
def functionalOpenEquiv (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (n : ℕ) :
    (OpenChains ℤ X U n →ₗ[ℤ] R) ≃+ OpenCochains R X U n :=
  (((integralSimplexBasis ((Opens.toTopCat X).obj U.unop) n).constr ℤ).symm.toAddEquiv).trans
    (singularCochainEquivSimplexFunction R X U n).symm.toAddEquiv

/-- The coordinate identification retains every literal simplex value. -/
theorem functionalOpenEquiv_eval (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (n : ℕ) (φ : OpenChains ℤ X U n →ₗ[ℤ] R)
    (s : OpenSimplex X U n) :
    singularCochainToSimplexFunction R X U n (functionalOpenEquiv R X U n φ) s =
      φ (singularChainOfSimplex ℤ X U n s) := by
  change (singularCochainEquivSimplexFunction R X U n)
    ((singularCochainEquivSimplexFunction R X U n).symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  change φ (integralSimplexBasis ((Opens.toTopCat X).obj U.unop) n s) = _
  rw [integralSimplexBasis_apply]
  rfl

#print axioms functionalOpenEquiv_eval
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
