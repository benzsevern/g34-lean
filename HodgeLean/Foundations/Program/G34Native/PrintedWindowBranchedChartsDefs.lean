module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamilyDefs
public import HodgeLean.Foundations.Program.BranchedFamilyChartsDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.BranchedFamilyCharts

/-! The chart set of sub-units 1b and 1c on a printed window total. Definition only. -/

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection)
open PrintedWindowHurwitzFamily (positionPoly)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- The branched chart set of the window total over `U`: sheet charts of the printed sphere map
off the twenty branch values `positionPoly b j`, and moving power charts about them.
Source: `branchedChartSet` (`BranchedFamilyChartsDefs.lean`); `printedCommonWindowFamily`
(`MarkedCompactCommonWindow.lean`); `positionPoly` (`PrintedWindowHurwitzFamilyDefs.lean`). -/
def printedChartSet (U : Set (boundary_punctured 17)) :
    Set (OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ)) :=
  branchedChartSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
    (fun y ↦ (F).sphere y.val) positionPoly

example (U : Set (boundary_punctured 17)) :
    printedChartSet hcover hmono U = branchedChartSet (fun b : U ↦ b.val.val)
      (windowProjection hcover hmono U) (fun y ↦ (F).sphere y.val) positionPoly := rfl

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts
