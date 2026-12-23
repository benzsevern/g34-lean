module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison
public import HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction
public import HodgeLean.Foundations.Program.TorusCohomologyDescent

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

/-- The cleared-denominator Prym numerator acting on the actual continued periods.
Source: G34 v1.5, Definition 3.2 and `GeometricPrymFamily.coefficient_fixed`. -/
def numerator
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    Module.End ℤ ((fullBasePeriods hcover hmono walks).fiber b) :=
  (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
    (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).coefficient).toIntLinearMap

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (x : (fullBasePeriods hcover hmono walks).fiber b) :
    numerator hcover hmono walks b x =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
        (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).coefficient x :=
  rfl


end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
