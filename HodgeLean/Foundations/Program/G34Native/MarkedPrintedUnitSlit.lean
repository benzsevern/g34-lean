module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlitProofs

/-! Implication from chart inclusion in the punctured unit polydisc and radius agreement to the
scale premise for the full-slit marking. -/

public section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit

/-- The deposited radius pulls each smoothing point into the common base when the chart lies there.
Source: `MarkedFullSlitFrame.pullback`, `markedRootPlumbingRadius` and `boundary_punctured`. -/
theorem pullback_mem
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hr : D.radius = markedRootPlumbingRadius)
    (hW : W ≤ boundary_punctured 17)
    (t : marked_smoothing_domain W) :
    MarkedFullSlitFrame.pullback D t.val ∈ boundary_punctured 17 :=
  pullback_mem_aux D hr hW t

example (D : MarkedDiagonalIntegralData chart select)
    (hr : D.radius = markedRootPlumbingRadius)
    (t : marked_smoothing_domain chart) :
    MarkedFullSlitFrame.pullback D t.val ∈ boundary_punctured 17 :=
  pullback_mem D hr inf_le_right t

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit
