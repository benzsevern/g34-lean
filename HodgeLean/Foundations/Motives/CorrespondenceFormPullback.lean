module

public import HodgeLean.Foundations.Motives.CorrespondencePullbackDifferentials

@[expose] public section

/-! # Pullback of algebraic differential forms and coordinate evaluation
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Pullback of algebraic exterior forms on analytic function algebras. -/
def formPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) (p : ℕ) :
    Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e U) p →ₗ[ℂ]
      Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d
        ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)) p :=
  Algebra.DeRham.map ℂ (holomorphicFunctionPullback d e f U) p

/-- Pullback on exterior forms evaluates by precomposing with the coordinate derivative. -/
theorem chartEvaluation_formPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ)
    (x : ComplexPoint X) (y : ComplexPoint Y) (p : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e U) p)
    {v : Fin d → ℂ}
    (hv : v ∈ chartSectionDomain X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) x)
    (hy : Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) y).source) :
    chartEvaluation X d ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)
      x p (formPullback d e f U p θ) v =
    (chartEvaluation Y e U y p θ (morphismChart d e f x y v)).compContinuousLinearMap
      (fderiv ℂ (morphismChart d e f x y) v) := by
  have hTy := morphismChart_mem_chartSectionDomain d e f U x y hv hy
  unfold formPullback
  induction θ using Algebra.DeRham.mk_induction with
  | mk a₀ w =>
      rw [Algebra.DeRham.map_mk, chartEvaluation_mk X d _ x p _ _ hv,
        chartEvaluation_mk Y e U y p a₀ w hTy]
      simp only [chartGeneratorEvaluation]
      rw [chartSection_holomorphicFunctionPullback d e f U x y a₀ hv hy]
      have hd : (fun j => chartSectionDifferential X d
          ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) x
          (holomorphicFunctionPullback d e f U (w j)) v) =
          (fun j => (chartSectionDifferential Y e U y (w j)
            (morphismChart d e f x y v)).comp
              (fderiv ℂ (morphismChart d e f x y) v)) := by
        funext j
        exact chartSectionDifferential_holomorphicFunctionPullback d e f U x y (w j) hv hy
      rw [hd, wedgeCovectors_compContinuousLinearMap, smul_compContinuousLinearMap]
  | zero =>
      rw [_root_.map_zero, chartEvaluation_zero, chartEvaluation_zero]
      exact ContinuousAlternatingMap.ext fun w => rfl
  | add a b ha hb =>
      simp only [map_add, Pi.add_apply, ha, hb,
        add_compContinuousLinearMap]
  | smul z a ha =>
      simp only [map_smul, Pi.smul_apply, ha,
        smul_compContinuousLinearMap]

/-- Pullback preserves the coordinate relations defining holomorphic forms. -/
theorem formPullback_mem_chartEvaluationKernel {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ) (p : ℕ)
    {θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e U) p}
    (hθ : θ ∈ chartEvaluationKernel Y e U p) :
    formPullback d e f U p θ ∈ chartEvaluationKernel X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) p := by
  apply (mem_chartEvaluationKernel_iff X d _ p _).mpr
  intro x v hv
  let y := Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v)
  have hy : Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) y).source :=
    mem_extChartAt_source (I := 𝓘(ℂ, Fin e → ℂ)) y
  have heval := chartEvaluation_formPullback d e f U x y p θ hv hy
  have hz : chartEvaluation Y e U y p θ (morphismChart d e f x y v) = 0 :=
    (mem_chartEvaluationKernel_iff Y e U p θ).mp hθ y _
      (morphismChart_mem_chartSectionDomain d e f U x y hv hy)
  exact heval.trans ((congrArg (fun η : (Fin e → ℂ) [⋀^Fin p]→L[ℂ] ℂ =>
    η.compContinuousLinearMap (fderiv ℂ (morphismChart d e f x y) v)) hz).trans
      (ContinuousAlternatingMap.ext fun w => rfl))

end HodgeLean.Foundations.Motives
