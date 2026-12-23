module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlitDefs

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameDefs

public section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit

theorem pullback_mem_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hr : D.radius = markedRootPlumbingRadius)
    (hW : W ≤ boundary_punctured 17)
    (t : marked_smoothing_domain W) :
    MarkedFullSlitFrame.pullback D t.val ∈ boundary_punctured 17 := by
  have hpullback : MarkedFullSlitFrame.pullback D t.val = t.val := by
    funext j
    change t.val j / (D.radius : ℂ) = t.val j
    rw [hr, markedRootPlumbingRadius, Complex.ofReal_one, div_one]
  rw [hpullback]
  exact hW t.property.1

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit
