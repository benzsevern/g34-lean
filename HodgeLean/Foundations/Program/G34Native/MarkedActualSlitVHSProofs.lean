module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => global_projection_isCoveringMap
local notation "hmonoActual" => printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
public theorem actualSlit_filtration_and_vhs_comparisons_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)) :
    let V := b2b_vhs (Fin 17 → ℂ) ActualPeriods
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) h
    (∀ b hb,
      let k := select (point b hb)
      MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b =
        ((Factor k).filtration (Cover k)).comap
          (b2_cplxMap (actualPeriodMark b hb).toAddMonoidHom)) ∧
    (∀ b hb, (V.F 1 b).map ((actualPeriodDualComparison b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb)))) ∧
    (∀ b hb x y,
      let k := select (point b hb)
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (actualPeriodDualComparison b hb x)
          (actualPeriodDualComparison b hb y)) := by
  exact ⟨actual_selectedFactor_filtrationPullback, actual_selectedFactor_vhs_comparisons h⟩

#print axioms actualSlit_filtration_and_vhs_comparisons_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparison
