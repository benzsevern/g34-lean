module

public import HodgeLean.Foundations.Motives.CorrespondenceFormProductKernel
public import Mathlib.LinearAlgebra.Quotient.Bilinear

@[expose] public section

/-! # Multiplication of actual holomorphic forms
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local instance] chartFieldModule chartFieldTower

/-- The algebraic form product descends through both sets of actual coordinate relations. -/
def holomorphicFormProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) (p q : ℕ) :
    HolomorphicForm X d U p →ₗ[ℂ] HolomorphicForm X d U q →ₗ[ℂ]
      HolomorphicForm X d U (p + q) :=
  let B := ((deRhamFormProduct (OpenHolomorphicFunctions X d U) p q).restrictScalars₁₂
    ℂ ℂ).compr₂ (chartEvaluationKernel X d U (p + q)).mkQ
  B.liftQ₂ (chartEvaluationKernel X d U p) (chartEvaluationKernel X d U q)
    (by
      intro a ha
      apply LinearMap.ext
      intro b
      exact (Submodule.Quotient.mk_eq_zero _).2
        (formProduct_mem_chartEvaluationKernel_left X d U p q a b ha))
    (by
      intro b hb
      apply LinearMap.ext
      intro a
      exact (Submodule.Quotient.mk_eq_zero _).2
        (formProduct_mem_chartEvaluationKernel_right X d U p q a b hb))

end HodgeLean.Foundations.Motives
