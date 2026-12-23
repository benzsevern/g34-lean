module

public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTower

/-!
# Instance fields of a supplier cyclic chart tower as global instances

The instance-implicit fields of `SupplierCyclicChartTower` (integrality, smoothness and
projectivity of `C₀`, `Y`, `Z`, `W₀`, `B₀`, finiteness of `p₀`, `q₀`, `γ`, `β₀`) are structure
fields, not global instances for `R.W₀` and the others. This module registers them, so every module
that states something over `R : SupplierCyclicChartTower D S h` finds them. No declaration is added.
-/

@[expose] public section

namespace HodgeLean.Foundations.Program

attribute [instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP

end HodgeLean.Foundations.Program
