module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationDefs
public import HodgeLean.Foundations.Program.G34Native.CompactChartContinuationConsumer
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlitDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

/-- Use the powered branch positions and original ordered tuple across the punctured base.
Source: `MarkedFullBaseGlobalSheet.centreCover` and G34 v1.5, Lemma 8.2. -/
def fullBaseIndex (b : boundary_punctured 17) : PrintedCoverIndex :=
  MarkedFullBaseGlobalSheet.centreIndex b

example (b : boundary_punctured 17) :
    markedPrintedGeometricPrymFamily.cover (fullBaseIndex b) =
      MarkedFullBaseGlobalSheet.centreCover b := rfl

/-- The integral period system on the actual full punctured base.
Source: `printedCommonWindowFamily`, `compactMove_continuation_laws` and
`CommonPrymVariation.lattice`. -/
def fullBasePeriods
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    b2_LatticeLocalSystem (boundary_punctured 17) :=
  let F := printedCommonWindowFamily hcover hmono
  let laws := compactMove_continuation_laws F walks
  CommonPrymVariation.lattice MarkedFullBaseGlobalSheet.centreCover
    (@compactMove F walks) laws.1 (fun p q z ↦ laws.2.1 p q z)

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (fullBasePeriods hcover hmono walks).fiber b ≃ₗ[ℤ]
      b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C :=
  LinearEquiv.refl ℤ _

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison
