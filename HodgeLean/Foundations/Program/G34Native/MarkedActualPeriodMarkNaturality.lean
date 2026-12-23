module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparisonDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs

/-! Naturality of the actual reference period mark under the saturated factor mark of a
deck-equivariant homeomorphism of the selected printed cover (step P4 of the G34 `hperiod`
recount). -/

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPeriodMarkNaturality

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => global_projection_isCoveringMap
local notation "hmonoActual" => printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

local notation "Cover" => markedPrintedGeometricPrymFamily.cover

local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

local notation "ActualAmbient" =>
  fullBasePeriods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- The underlying period of the actual mark is the slit ambient image of the saturated mark.
Source: `MarkedActualRationalComparison.actualPeriodMark` and `saturatedProjectorMarkOfAmbient`
(both restrictions act by the ambient marking on underlying elements). -/
theorem actualPeriodMark_val
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (y : (ActualPeriods).fiber b) :
    (MarkedActualRationalComparison.actualPeriodMark b hb y).val =
      MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
        (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b y :
          (ActualAmbient).fiber b) :=
  rfl

/-- The saturated factor mark acts on underlying periods by the period marking.
Source: `MarkedReferencePrymMotion.factorMark` (restriction of `retainedCoverPeriodMark`). -/
theorem factorMark_val (k : PrintedCoverIndex)
    (e : (Cover k).C ≃ₜ (Cover k).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (x : (markedPrintedGeometricPrymFamily.factor k).lattice (Cover k)) :
    (MarkedReferencePrymMotion.factorMark e he x).val =
      retainedCoverPeriodMark (C := Cover k) (D := Cover k) e x.val :=
  rfl

set_option maxHeartbeats 400000 in
/-- Step P4: for a deck-equivariant homeomorphism `e` of the selected printed cover at a
positive-slit point, the saturated factor mark of `e` carries the actual period mark of `y` to
the actual period mark of `y'`, where the slit ambient image of the saturated mark of `y'` is the
period marking of `e` applied to that of `y`.
Source: `MarkedReferencePrymMotion.factorMark` (restriction of `retainedCoverPeriodMark`) and
`actualPeriodMark_val`. -/
theorem actualPeriodMark_factorMark
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (e : (Cover (select (point b hb))).C ≃ₜ (Cover (select (point b hb))).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (y y' : (ActualPeriods).fiber b)
    (hy : MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
        (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b y' :
          (ActualAmbient).fiber b) =
      retainedCoverPeriodMark (C := Cover (select (point b hb))) (D := Cover (select (point b hb))) e
        (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
          (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b y :
            (ActualAmbient).fiber b))) :
    MarkedReferencePrymMotion.factorMark e he (MarkedActualRationalComparison.actualPeriodMark b hb y) =
      MarkedActualRationalComparison.actualPeriodMark b hb y' := by
  apply Subtype.ext
  exact (factorMark_val (select (point b hb)) e he
      (MarkedActualRationalComparison.actualPeriodMark b hb y)).trans
    ((congrArg (fun z ↦ retainedCoverPeriodMark (C := Cover (select (point b hb)))
        (D := Cover (select (point b hb))) e z) (actualPeriodMark_val b hb y)).trans
      (hy.symm.trans (actualPeriodMark_val b hb y').symm))

#print axioms actualPeriodMark_factorMark

end HodgeLean.Foundations.Program.G34Native.MarkedActualPeriodMarkNaturality
