module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCellularComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedSelectedCellEndpoints
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedFactorCellularEquiv

/-! Appendix A coordinates on the reference marked Prym. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

/-- The explicit family used to read the marked reference coordinates.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`MarkedReferenceAppendixCells.appendix_cells_nonempty`. -/
def markedReferenceAppendixCellFamily : MarkedReferenceAppendixCells.AppendixCells :=
  Classical.choice MarkedReferenceAppendixCells.appendix_cells_nonempty

example : Function.Injective markedReferenceAppendixCellFamily.cells.vert :=
  (MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily).1

/-- Read the printed coordinates of the actual reference factor via its marked cells.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`MarkedReferenceAppendixCells.AppendixCells.coordinatesOf`. -/
def markedReferencePrymParabolicCoordinates :
    WithJ (a := -3) (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩ ≃ₗ[ParabolicK] ((Fin 4 ⊕ Fin 4) → ParabolicK) :=
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
  markedReferenceAppendixCellFamily.coordinatesOf ha.1 ha.2.1 ha.2.2

example : markedReferencePrymParabolicCoordinates 0 = 0 := map_zero _

/-- Rational coordinates of the same marked reference Prym.
Source: restriction of scalars of the Appendix A cellular comparison. -/
def markedReferencePrymRationalCoordinates :
    HQ (P).X 1 ≃ₗ[ℚ] ((Fin 4 ⊕ Fin 4) → ParabolicK) :=
  let action : {T : Module.End ℚ (HQ (P).X 1) // T ∘ₗ T = (-3 : ℚ) • LinearMap.id} :=
    ⟨(P).W.J, (P).W.J_sq⟩
  (WithJ.equiv action).symm.trans (markedReferencePrymParabolicCoordinates.restrictScalars ℚ)

example : markedReferencePrymRationalCoordinates 0 = 0 := map_zero _

end HodgeLean.Foundations.Program.G34Native
