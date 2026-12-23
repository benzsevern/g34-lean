module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceSourceChart
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionProductChart
public import HodgeLean.Foundations.Motives.CorrespondenceCompressedNormalDiskMap
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClass

@[expose] public section

/-! # Literal source models for the original projection-normal disk map -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original disk map in the actual compressed source chart retains
both radial factors and the original coordinate order.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
theorem projectionSliceSourceChart_model_formula
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (n r p : ℕ) (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (e : OpenPartialHomeomorph N ((Fin r → ℂ) × (Fin p → ℂ)))
    (S : Set N) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : N) (V : Set (Fin p → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin p → ℂ) ρ ⊆ V)
    (a : M) (ha : (a, (0 : Fin p → ℂ)) ∈ (projectionSliceSourceChart n p l).source)
    (v : Fin (n + p) → ℂ) :
    let s := projectionSliceSourceChart n p l
    let z := chartModelEmbedding (n + p) s (a, 0) ha v
    let A := a3b5_appendCoordinatesEquiv n p
    let b := OpenPartialHomeomorph.univBall (Fin.append (l a) (0 : Fin p → ℂ))
      (chartRadius (n + p) s (a, 0) ha)
    let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
    (z.1, compressedNormalDiskMap r p e S hS x V hV ρ hρ hball z.2) =
      (projectionProductChart n r p l e).symm
        ((e x).1, A ((A.symm (b v)).1, k ((A.symm (b v)).2 + 0))) := by
  let A := a3b5_appendCoordinatesEquiv n p
  let b := OpenPartialHomeomorph.univBall (Fin.append (l a) (0 : Fin p → ℂ))
    (chartRadius (n + p) (projectionSliceSourceChart n p l) (a, 0) ha)
  let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
  change (l.symm (A.symm (b v)).1, e.symm ((e x).1, k ((A.symm (b v)).2 + 0))) =
    (l.symm (A.symm (A ((A.symm (b v)).1, k ((A.symm (b v)).2 + 0)))).1,
      e.symm ((e x).1, (A.symm (A ((A.symm (b v)).1, k ((A.symm (b v)).2 + 0)))).2))
  rw [A.symm_apply_apply]

end HodgeLean.Foundations.Motives
