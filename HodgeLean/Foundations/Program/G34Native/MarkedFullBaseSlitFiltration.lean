module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltrationProofs

/-! Implication from the polarized full-base Prym periods to preservation of
the printed slit filtration by their period-evaluation comparison. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (select point)
open MarkedFullBasePrymTransport (integralAssembly)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- The full-base period evaluation carries the induced filtration to the printed Prym
filtration using the same saturated marking as the integral assembly.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`, `selectedFactorPeriodsOfAmbient_mark`,
`MarkedFullBasePrymTransport.integralAssembly`, and `sixfold_markedHodgeOne`. -/
theorem integralAssembly_preserves_slit_filtration
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks)) :
    ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      ((b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))) :=
  integralAssembly_preserves_slit_filtration_aux hcover hmono walks h

example := @integralAssembly_preserves_slit_filtration

#print axioms integralAssembly_preserves_slit_filtration

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration
