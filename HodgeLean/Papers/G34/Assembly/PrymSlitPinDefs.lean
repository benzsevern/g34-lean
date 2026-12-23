module

public import HodgeLean.Papers.G34.Assembly.PrymSlitDatum
public import HodgeLean.Foundations.Program.G34Native.MarkedActualSlitVHS
public import HodgeLean.Foundations.Program.G34Native.MarkedActualT1PolarizedFamily

@[expose] public section

/-!
# The choice-free slit datum on the Prym period VHS (Leray chain D, unit F′2): definitions

`prymSlitData` is the slit datum of the printed unit slit whose variation is the Prym period VHS
and whose comparison is `actualPeriodDualComparison`, built field by field from unit F′1; no
existential is read.

The variation field is definitional: it stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until
chain C supplies `gmFlatIso`. The field `variation := PrymVHS` reads the local system of the
Prym period VHS as the Prym local system by definition; it is not the sheaf comparison of
`lem:gm`.

Assembly instrument: definitions only.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "PrymVHS" => b2b_vhs (Fin 17 → ℂ) (ActualPeriods)
  (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
  (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) actual_t1_polarized_family

set_option maxHeartbeats 400000 in
/-- The Prym period VHS on the printed unit slit with the period comparison
`actualPeriodDualComparison`; no existential is read. The variation field is definitional: it
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`; the
variation is `PrymVHS`, and its local system is read as the Prym local system by definition.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemmas 8.1–8.2 (checked against source);
`actualSlit_filtration_and_vhs_comparisons`, `actualPeriodDualComparison`. -/
def prymSlitData :
    MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select where
  radius := markedRootPlumbingRadius
  radius_pos := show 0 < markedRootPlumbingRadius from zero_lt_one
  chart_mem b hb := (point b hb).property
  variation := PrymVHS
  weight_one := rfl
  effective b := by
    change b2b_filtration ((ActualPeriods).fiber b)
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual b) 0 = ⊤
    simp only [b2b_filtration, b2b_weightOne, le_refl, ite_true]
  lattice := integralDualLattice
  lattice_fg := integralDualLattice_fg
  lattice_span := integralDualLattice_span
  lattice_flat := integralDualLattice_flat
  compare := MarkedActualRationalComparison.actualPeriodDualComparison
  compare_filtration :=
    (MarkedActualRationalComparison.actualSlit_filtration_and_vhs_comparisons
      actual_t1_polarized_family).2.1
  compare_polarization :=
    (MarkedActualRationalComparison.actualSlit_filtration_and_vhs_comparisons
      actual_t1_polarized_family).2.2
  compare_integral := actualPeriodDualComparison_integral
  reference := markedRootPlumbingReference
  reference_pos := marked_root_plumbing_reference_pos

end HodgeLean.Papers.G34.G34PrymSlitDatum
