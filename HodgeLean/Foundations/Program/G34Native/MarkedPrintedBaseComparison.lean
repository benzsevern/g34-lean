module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonProofs

/-! Implication from the positive slit condition to agreement of the full-base and slit
indices for the same powered chart. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison

/-- The full-base and positive-slit period constructions use the same printed cover index.
Source: `MarkedFullBaseGlobalSheet.centreCover` and `markedRootPlumbingSelector`. -/
theorem fullBaseIndex_eq_slit
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    fullBaseIndex b = MarkedPrintedUnitSlit.select (MarkedPrintedUnitSlit.point b hb) :=
  fullBaseIndex_eq_slit_aux b hb

#print axioms fullBaseIndex_eq_slit

example (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    markedPrintedGeometricPrymFamily.cover (fullBaseIndex b) =
      markedPrintedGeometricPrymFamily.cover
        (MarkedPrintedUnitSlit.select (MarkedPrintedUnitSlit.point b hb)) :=
  congrArg markedPrintedGeometricPrymFamily.cover (fullBaseIndex_eq_slit b hb)

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison
