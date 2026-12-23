module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicSimplexValue
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainDescent

@[expose] public section

/-! An actual rational singular one-cochain constructed from normalized logarithmic path values. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw rational one-cochain of a continuous punctured-plane function on an open.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def logarithmicRawOneCochain (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) : OpenCochains ℚ T (Opposite.op U) 1 :=
  singularCochainOfSimplexFunction ℚ T (Opposite.op U) 1
    (fun σ => logarithmicSimplexValue u
      ((TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
        (Opposite.op (SimplexCategory.mk 1))) σ))

/-- The raw cochain retains its specified normalized logarithmic value on every literal basis simplex.
Source: Bredon, Sheaf Theory, III.1; Mathlib coproduct evaluation. -/
theorem logarithmicRawOneCochain_eval (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) (σ : OpenSimplex T (Opposite.op U) 1) :
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
        (logarithmicRawOneCochain T U u) σ =
      logarithmicSimplexValue u
        ((TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
          (Opposite.op (SimplexCategory.mk 1))) σ) := by
  exact congrFun (singularCochainToSimplexFunction_ofFunction ℚ T (Opposite.op U) 1 _) σ

#print axioms logarithmicRawOneCochain
#print axioms logarithmicRawOneCochain_eval
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
