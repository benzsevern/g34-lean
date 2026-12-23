module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparisonProofs

/-! Implication from the retained cover marking to agreement of the full-base and
plumbing Betti comparisons on the same saturated period coordinates. -/

public section

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBasePrymTransport (periods filtration form inclusion slitAmbientMark integralAssembly)
open MarkedPrintedUnitSlit (point select)

local notation "e" => markedRootPlumbingExponent
local notation "Printed" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
/-- Compare the two Betti maps by evaluating on corresponding periods in the retained cover.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`,
`markedPlumbing_retainedPeriodComparison` and `selectedFactorPeriodsOfAmbient_mark`. -/
theorem compare_in_retained_period_coordinates
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    ∃ mark : ∀ b hb, (periods hcover hmono walks).fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb),
      ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
        let t := MarkedPlumbingSlitPrym.chartPoint e b hb
        let k := select (point b hb)
        let C := (markedPlumbingTransportedPrymFamily e he).cover t
        let D := (Printed).cover k
        let B := (markedPlumbingTransportedPrymFamily e he).factor t
        let P := (Printed).factor k
        ∃ E : C.C ≃ₜ D.C,
          (∀ z, D.map (E z) = C.map z) ∧
          (∀ g x,
            retainedCoverPeriodMark (C := C) (D := D) E (curvePeriodLinearAction C g x) =
              curvePeriodAction D g (retainedCoverPeriodMark (C := C) (D := D) E x)) ∧
          (∀ l : (periods hcover hmono walks).fiber b,
            retainedCoverPeriodMark (C := C) (D := D) E (mark b hb l) =
              slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l)) ∧
          ∀ (x : b2b_dual ((periods hcover hmono walks).fiber b))
            (l : (periods hcover hmono walks).fiber b),
            ∃ l' : P.lattice D,
              (l' : b3_periodLattice ℂ D.C) =
                slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l) ∧
              P.h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' =
                B.h1 C (MarkedPlumbingSlitPrym.cmp e he (periods hcover hmono walks) mark b hb x) (mark b hb l) :=
  compare_in_retained_period_coordinates_aux hcover hmono walks h he

example := @compare_in_retained_period_coordinates

#print axioms compare_in_retained_period_coordinates

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison
