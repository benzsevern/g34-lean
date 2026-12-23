module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedE4TransportBridge

/-! Inverse form of the E4 bridge (U0 recount step P2): the inverse of the continuation
transport of the full-base period lattice along a powered reference meridian is the period mark
of the inverse compact lift. This is the variance that the right side of `hperiod` uses. -/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedReferenceMeridianGeometry (CompactLift)
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBasePeriods)

local notation "Dref" => centreCover referenceParameter
local notation "loopAt" j => boundary_loop (fun _ ↦ markedRootPlumbingReference) j

section

variable (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "F" => printedCommonWindowFamily hcover hmono

set_option maxHeartbeats 400000 in
/-- The inverse period-lattice action on the powered meridian is the period mark of the inverse
supported-sweep compact lift.
Source: G34 v1.5, §8.1 Lemmas 8.1–8.2 (checked against source);
`g34_e4_fullBase_period_transport_eq_compactLift` and `b6m_H1Equiv_symm_aux`. -/
public theorem g34_e4_fullBase_period_inverse_transport_eq_compactLift
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (E : CompactLift F hF j)
    (x : b3_periodLattice ℂ (Dref).C) :
    ((fullBasePeriods hcover hmono walks).transport
        (Path.Homotopic.Quotient.mk (loopAt j))).symm x =
      retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm x := by
  let T := (fullBasePeriods hcover hmono walks).transport (Path.Homotopic.Quotient.mk (loopAt j))
  apply T.injective
  refine (T.apply_symm_apply x).trans ?_
  refine Eq.symm ((g34_e4_fullBase_period_transport_eq_compactLift hcover hmono walks
    hF j E _).trans ?_)
  change CommonPrymVariation.periodMark Dref (b6m_H1Equiv E.val
      ((CommonPrymVariation.periodMark Dref).symm (CommonPrymVariation.periodMark Dref
        (b6m_H1Equiv E.val.symm ((CommonPrymVariation.periodMark Dref).symm x))))) = x
  rw [LinearEquiv.symm_apply_apply, ← b6m_H1Equiv_symm_aux, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end

#print axioms g34_e4_fullBase_period_inverse_transport_eq_compactLift

end HodgeLean.Foundations.Program.G34Native
