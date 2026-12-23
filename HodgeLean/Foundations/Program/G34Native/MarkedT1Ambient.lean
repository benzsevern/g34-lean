module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1AmbientProofs

/-! Implication from the equality of the full-base and positive-slit compact cover
indices to the integral Jacobian period marking used in the Prym lattice assembly. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedPrintedBaseComparison (fullBaseIndex fullBaseIndex_eq_slit fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

set_option maxHeartbeats 400000 in
/-- The ambient argument used by the Prym lattice assembly integrates the compact-cover identification.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.5 and §8.1, Lemmas 8.1–8.2 (checked against source). -/
public theorem slitAmbientMark_eq_integrated
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks b hb =
      actualSlitAmbientMark hcover hmono walks b hb :=
  slitAmbientMark_eq_integrated_aux hcover hmono walks b hb

#print axioms slitAmbientMark_eq_integrated

end HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient
