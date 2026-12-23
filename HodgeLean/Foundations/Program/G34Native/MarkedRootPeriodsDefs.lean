module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Conjugate the rational action of the actual Prym on the positive slit.
Source: G34 v1.5, Lemma 3.3 and Lemma 8.2; `MarkedDiagonalIntegralData.compare`. -/
def marked_slit_rational_operator
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) : Module.End ℚ (D.variation.L.fiber b) :=
  let P := markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s ⟨_, D.chart_mem b hb⟩)
  let e := D.compare b hb
  e.symm.toLinearMap ∘ₗ P.W.J ∘ₗ e.toLinearMap

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) : marked_slit_rational_operator D b hb 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Program.G34Native
