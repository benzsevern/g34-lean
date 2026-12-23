module

public import HodgeLean.Foundations.Motives.CorrespondenceMorphismCharts

@[expose] public section

/-! # The coordinate chain rule for holomorphic pullback
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped ContDiff Manifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Coordinate differentials of pulled holomorphic functions obey the chain rule. -/
theorem chartSectionDifferential_holomorphicFunctionPullback
    {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ)
    (x : ComplexPoint X) (y : ComplexPoint Y) (g : OpenHolomorphicFunctions Y e U)
    {v : Fin d → ℂ}
    (hv : v ∈ chartSectionDomain X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) x)
    (hy : Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) y).source) :
    chartSectionDifferential X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)
      x (holomorphicFunctionPullback d e f U g) v =
    (chartSectionDifferential Y e U y g (morphismChart d e f x y v)).comp
      (fderiv ℂ (morphismChart d e f x y) v) := by
  have hTy := morphismChart_mem_chartSectionDomain d e f U x y hv hy
  have hv' : v ∈ (chartAt (Fin d → ℂ) x).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id,
      ModelWithCorners.range_eq_univ, Set.inter_univ] using hv.1
  have hy' : Point.map f ((chartAt (Fin d → ℂ) x).symm v) ∈
      (chartAt (Fin e → ℂ) y).source := by
    simpa only [extChartAt_coe_symm, extChartAt_source,
      modelWithCornersSelf_coe_symm, Function.comp_id] using hy
  have hF := (analyticAt_morphismChart d e f x y hv' hy').differentiableAt
  have hg : DifferentiableAt ℂ (chartSection Y e U y g)
      (morphismChart d e f x y v) :=
    ((chartSection_contDiffWithinAt Y e U y g hTy).contDiffAt
      ((isOpen_chartSectionDomain Y e U y).mem_nhds hTy)).differentiableAt (by simp)
  have hcont : ContinuousAt
      (fun w => Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm w)) v :=
    (Point.continuousMap f).continuous.continuousAt.comp
      ((chartAt (Fin d → ℂ) x).continuousAt_symm hv')
  have heq : Filter.EventuallyEq (nhds v)
      (chartSection X d ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)
        x (holomorphicFunctionPullback d e f U g))
      (chartSection Y e U y g ∘ morphismChart d e f x y) := by
    filter_upwards [(isOpen_chartSectionDomain X d _ x).mem_nhds hv,
      hcont ((chartAt (Fin e → ℂ) y).open_source.mem_nhds hy')] with w hw hwy
    apply chartSection_holomorphicFunctionPullback d e f U x y g hw
    simpa only [extChartAt_source, Set.mem_preimage] using hwy
  rw [chartSectionDifferential, chartSectionDifferential,
    fderivWithin_of_isOpen (isOpen_chartSectionDomain X d _ x) hv,
    fderivWithin_of_isOpen (isOpen_chartSectionDomain Y e U y) hTy, heq.fderiv_eq]
  exact fderiv_fun_comp v hg hF

end HodgeLean.Foundations.Motives
