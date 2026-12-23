module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpanProofs

/-! # Integral closed-word representatives for Appendix cellular homology

Implication from the ordered Appendix cells and their printed monodromy to integral
closed-word representatives of cellular homology classes.
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
open HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord

namespace HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan

local notation "C₀" => markedPrintedCover printedCoverBase

/-- Every integral cellular class is the class of the signed edge chain of a based closed word.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3) (G34), v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta`
(cell model checked against source). -/
theorem appendix_cellular_class_closed_word (A : AppendixCells) (z : hg2_H1 ℤ (C₀).root) :
    ∃ (w : Word)
      (_hw : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w) = 1)
      (c : LinearMap.ker (hg2_bd1 ℤ (C₀).root)),
      c.val = edgeChain 1 w ∧ Submodule.Quotient.mk c = z :=
  Proofs.appendix_cellular_class_closed_word_aux A z

example (A : AppendixCells) (z : hg2_H1 ℤ (C₀).root) :
    ∃ (w : Word)
      (_hw : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w) = 1)
      (c : LinearMap.ker (hg2_bd1 ℤ (C₀).root)),
      c.val = edgeChain 1 w ∧ Submodule.Quotient.mk c = z :=
  appendix_cellular_class_closed_word A z

#print axioms appendix_cellular_class_closed_word

end HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan
