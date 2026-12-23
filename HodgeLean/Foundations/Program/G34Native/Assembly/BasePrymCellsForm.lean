module

public import HodgeLean.Foundations.Program.G34Native.Assembly.BasePrymCellsFormProofs

/-! # The base Prym polarization reads the Appendix A cells' form (unit FM-5b)

Unit FM-5b. For every appendix pin `pin`, the polarization form of the base
Prym `(Prym).fiber printedCoverBase` is, through `pin.rationalCoordinates`, a nonzero rational
multiple `c` of the `ϑ`-coefficient of the cells' Hermitian form `ūᵀ (ϑ S) v`.

The witness is `c = c₀ · |G|`, where `c₀ = ε/6` (`ε = ±1`) is the scale of
`factor_intersection_transport_aux` and `|G| = Fintype.card PrintedReflectionGroup` is the factor of
`printedTupleCellular_cup`. The sign `ε` is produced existentially by
`CurveFactorData.scalarCup_polarization_of_cap`, so the statement is existential in `c`.

Scope. Claimed: the base-side link, for the pin's own coordinates,
with no hypothesis beyond the pin. Not claimed: the polarization law of `pin.endpointComparison`
(unit FM-5a), nor `CellsReadsSlitForm` (unit FM-5c), which composes this with FM-5a and
`compare_polarization`.
Implication from the Proposition 7.1 chain; no new geometric input. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.G34BasePrymCellsForm

open G34ModelCoordinates

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

set_option maxHeartbeats 400000 in
/-- The polarization form of the base Prym, read through the rational Appendix A coordinates of an
appendix pin, is a nonzero rational multiple of the `ϑ`-coefficient of the cells' form.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §7, Proposition 7.1 (Hermitian form `= c h`, `c ∈ ℚˣ`),
Lemma 7.2 (`h = ϑ𝒮`) and Appendix A (Gram matrix of `𝒮`) (checked against source). -/
theorem basePrym_reads_cellsForm {slitPin : G34SlitComparisonPin}
    {curvePin : G34CurvePeriodMarkPin slitPin} (pin : G34PhiAppendixCellPin slitPin curvePin) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x y : HQ (BasePrym).X 1,
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
          ((Prym).nondegenerate printedCoverBase) x y =
        ((c : 𝕂) * cellsForm (pin.rationalCoordinates x) (pin.rationalCoordinates y)).im :=
  basePrym_reads_cellsForm_aux pin

example {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}
    (pin : G34PhiAppendixCellPin slitPin curvePin) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x y : HQ (BasePrym).X 1,
      polarizationForm (torusCohomology_cupProductOf (BasePrym).X)
          ((Prym).nondegenerate printedCoverBase) x y =
        ((c : 𝕂) * cellsForm (pin.rationalCoordinates x) (pin.rationalCoordinates y)).im :=
  basePrym_reads_cellsForm pin

#print axioms basePrym_reads_cellsForm

end HodgeLean.Foundations.Program.G34Native.G34BasePrymCellsForm
