module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicPullback

@[expose] public section

/-! # Chart calculus for holomorphic morphisms
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped ContDiff Manifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The coordinate expression of a morphism in two chosen analytic charts. -/
def morphismChart {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (x : ComplexPoint X) (y : ComplexPoint Y) :
    (Fin d → ℂ) → (Fin e → ℂ) :=
  chartAt (Fin e → ℂ) y ∘ Point.map f ∘ (chartAt (Fin d → ℂ) x).symm

/-- A morphism's coordinate expression is analytic wherever both charts apply. -/
theorem analyticAt_morphismChart {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (x : ComplexPoint X) (y : ComplexPoint Y) {v : Fin d → ℂ}
    (hv : v ∈ (chartAt (Fin d → ℂ) x).target)
    (hy : Point.map f ((chartAt (Fin d → ℂ) x).symm v) ∈
      (chartAt (Fin e → ℂ) y).source) :
    AnalyticAt ℂ (morphismChart d e f x y) v := by
  have hx := (chartAt (Fin d → ℂ) x).map_target hv
  have h := ((contMDiffAt_iff_of_mem_source hx hy).1
    (spec_contMDiff_pointMap X Y d e f _)).2
  have h' : ContDiffWithinAt ℂ ω
      (chartAt (Fin e → ℂ) y ∘ Point.map f ∘ (chartAt (Fin d → ℂ) x).symm)
      Set.univ v := by
    simpa [extChartAt, OpenPartialHomeomorph.extend,
      (chartAt (Fin d → ℂ) x).right_inv hv] using h
  exact (h'.contDiffAt Filter.univ_mem).analyticAt

/-- A coordinate point above an inverse-image open maps into the target section domain. -/
theorem morphismChart_mem_chartSectionDomain {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ)
    (x : ComplexPoint X) (y : ComplexPoint Y) {v : Fin d → ℂ}
    (hv : v ∈ chartSectionDomain X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) x)
    (hy : Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) y).source) :
    morphismChart d e f x y v ∈ chartSectionDomain Y e U y := by
  refine ⟨(extChartAt 𝓘(ℂ, Fin e → ℂ) y).map_source hy, ?_⟩
  change (extChartAt 𝓘(ℂ, Fin e → ℂ) y).symm
    ((extChartAt 𝓘(ℂ, Fin e → ℂ) y)
      (Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v))) ∈
      (Opposite.unop U : Opens (ComplexPoint Y))
  rw [(extChartAt 𝓘(ℂ, Fin e → ℂ) y).left_inv hy]
  exact hv.2

/-- Local coordinate values of pulled holomorphic functions are compositions. -/
theorem chartSection_holomorphicFunctionPullback {X Y : Over (Spec ↧ℂ)} (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) (U : (Opens (TopCat.of (ComplexPoint Y)))ᵒᵖ)
    (x : ComplexPoint X) (y : ComplexPoint Y) (g : OpenHolomorphicFunctions Y e U)
    {v : Fin d → ℂ}
    (hv : v ∈ chartSectionDomain X d
      ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U) x)
    (hy : Point.map f ((extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm v) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) y).source) :
    chartSection X d ((Opens.map (TopCat.ofHom (Point.continuousMap f))).op.obj U)
      x (holomorphicFunctionPullback d e f U g) v =
    chartSection Y e U y g (morphismChart d e f x y v) := by
  rw [chartSection_apply_of_mem X d _ x _ hv,
    chartSection_apply_of_mem Y e U y g
      (morphismChart_mem_chartSectionDomain d e f U x y hv hy)]
  change g.1 _ = g.1 _
  apply congrArg g.1
  apply Subtype.ext
  exact ((extChartAt 𝓘(ℂ, Fin e → ℂ) y).left_inv hy).symm

end HodgeLean.Foundations.Motives
