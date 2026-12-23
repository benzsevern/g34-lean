module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts
public import HodgeLean.Adapters.NormalConeB4aClassChartRegularity

@[expose] public section

/-! # Centered analytic charts with the original normal coordinates first
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Put the original normal coordinates first and center the full chart at
the specified point, using the original complex-linear coordinate ordering.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def centeredNormalChart {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M) :
    OpenPartialHomeomorph M (Fin (p + r) → ℂ) :=
  let A := (ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) (Fin p → ℂ)).trans
    (a3b5_appendCoordinatesEquiv p r)
  (e.trans A.toHomeomorph.toOpenPartialHomeomorph).trans
    (Homeomorph.subRight (A (e x))).toOpenPartialHomeomorph

example {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M) :
    centeredNormalChart e x x = 0 := sub_self _

/-- The actual centered normal chart is analytic on its full source whenever
the original chart has holomorphic coordinates.
Source: Bott--Tu, §6; complex-linear coordinate permutation and translation. -/
theorem centeredNormalChart_contMDiffOn (X : Over (Spec ↧ℂ)) (d r p : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
    (he : a3b4_IsHolChart X.hom e) (x : ComplexPoint X) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (p + r) → ℂ) ω
      (centeredNormalChart e x) (centeredNormalChart e x).source := by
  let A := (ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) (Fin p → ℂ)).trans
    (a3b5_appendCoordinatesEquiv p r)
  change ContMDiffOn _ _ _ (fun y => A (e y) - A (e x)) _
  have h : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (p + r) → ℂ) ω
      (fun y => A (e y) - A (e x)) e.source :=
    (A.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (a3b4a_classHolomorphicChart_contMDiffOn X d r p e he)).sub contMDiffOn_const
  exact h.mono (fun _ hy => hy.1.1)

end HodgeLean.Foundations.Motives
