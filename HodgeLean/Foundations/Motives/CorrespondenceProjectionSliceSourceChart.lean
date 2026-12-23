module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Original analytic source charts for projection-normal slices -/
noncomputable section
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives

/-- The original first-factor chart and identity normal coordinates,
concatenated in their original complex order.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
def projectionSliceSourceChart
    {M : Type} [TopologicalSpace M] (n p : ℕ)
    (l : OpenPartialHomeomorph M (Fin n → ℂ)) :
    OpenPartialHomeomorph (M × (Fin p → ℂ)) (Fin (n + p) → ℂ) :=
  (l.prod (OpenPartialHomeomorph.refl (Fin p → ℂ))).trans
    (a3b5_appendCoordinatesEquiv n p).toHomeomorph.toOpenPartialHomeomorph

end HodgeLean.Foundations.Motives
