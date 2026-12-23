module

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWinding

/-! # The chosen winding character for the assembly binders `winding`, `hWinding`

`g34_actual_theoremA_of_premises` and the Top entry points take a character of the labelled
braid group with values in `Multiplicative (Fin 17 → ℚ)` sending the `j`-th plumbing turn to
the `j`-th basis vector (`winding`, `hWinding`). This file reads that character from
`MarkedReferenceBraidReadout.marked_plumbing_twist_winding` and states its law at the exact
binder type.
Assembly instrument: supplies one premise of the assembly; it is not evidence for the others. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.G34ActualWinding

-- choice-def: characterised by g34Winding_positive below (its values on the generating turns)
/-- The winding character of the labelled braid group read from
`marked_plumbing_twist_winding`.
Source: G34 v1.5, §8, Lemma 8.2 and Appendix A, through
`MarkedReferenceBraidReadout.marked_plumbing_twist_winding`. -/
def g34Winding :
    FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ) :=
  MarkedReferenceBraidReadout.marked_plumbing_twist_winding.choose

/-- The chosen character sends the `j`-th positive plumbing turn to the `j`-th basis vector;
this is the binder `hWinding` of `g34_actual_theoremA_of_premises` at `winding := g34Winding`.
Source: `MarkedReferenceBraidReadout.marked_plumbing_twist_winding`. -/
theorem g34Winding_positive (j : Fin 17) :
    g34Winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1) :=
  MarkedReferenceBraidReadout.marked_plumbing_twist_winding.choose_spec j

#print axioms g34Winding
#print axioms g34Winding_positive

end HodgeLean.Foundations.Program.G34Native.G34ActualWinding
