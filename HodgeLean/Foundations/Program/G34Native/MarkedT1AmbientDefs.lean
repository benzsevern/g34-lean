module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.RetainedCoverComparison

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedPrintedBaseComparison (fullBaseIndex fullBaseIndex_eq_slit fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

/-- Identify the compact curves at the full-base and slit indices of the same point.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.5 and §8.1, Lemmas 8.1–8.2 (checked against source). -/
@[expose] public def slitCompactIdentification
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (centreCover b).C ≃ₜ (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C :=
  fullBaseIndex_eq_slit b hb ▸
    (Homeomorph.refl (centreCover b).C :
      (centreCover b).C ≃ₜ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)

/-- Integrate the homology map of the chart's compact-cover identification.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.5 and §8.1, Lemmas 8.1–8.2 (checked against source). -/
@[expose] public def actualSlitAmbientMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (fullBasePeriods hcover hmono walks).fiber b ≃ₗ[ℤ]
      b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C :=
  retainedCoverPeriodMark (C := centreCover b)
    (D := markedPrintedGeometricPrymFamily.cover (select (point b hb))) (slitCompactIdentification b hb)

#print axioms slitCompactIdentification
#print axioms actualSlitAmbientMark

end HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient
