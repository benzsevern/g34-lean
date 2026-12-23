module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordProofs

/-! # Cellular classes of closed lifts of Appendix words

Implication from the ordered Appendix cells, a word with trivial monodromy, and the
based lift data of braid-switch statement 12. The word representation is supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord

local notation "C₀" => markedPrintedCover printedCoverBase

set_option maxHeartbeats 400000 in
/-- The boundary telescopes to zero when the monodromy returns to the initial sheet.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
theorem appendix_closed_word_boundary (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    hg2_bd1 ℤ (C₀).root (edgeChain 1 w) = 0 :=
  Proofs.appendix_closed_word_boundary_aux A w hγ

set_option maxHeartbeats 400000 in
example (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    hg2_bd1 ℤ (C₀).root (edgeChain 1 w) = 0 :=
  appendix_closed_word_boundary A w hγ

set_option maxHeartbeats 400000 in
/-- Concatenating the lifted ordered arcs realizes the signed cellular chain modulo boundaries.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
theorem appendix_closed_word_path_chain (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    ∃ (β : Path appendixBasepoint appendixBasepoint)
      (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet) (loop : C(UnitAddCircle, (C₀).C)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w ∧
      (∀ s, (C₀).puncturedMap (lift s) = β s) ∧
      (∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) = ((lift s : (C₀).puncturedSurface) : (C₀).C)) ∧
      b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge (edgeChain 1 w)) =
        b6m_chainQuotientMap _ (loopCycle ℤ loop).1 :=
  Proofs.appendix_closed_word_path_chain_aux A w hγ

set_option maxHeartbeats 400000 in
example (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1) :
    ∃ (β : Path appendixBasepoint appendixBasepoint)
      (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet) (loop : C(UnitAddCircle, (C₀).C)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w ∧
      (∀ s, (C₀).puncturedMap (lift s) = β s) ∧
      (∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) = ((lift s : (C₀).puncturedSurface) : (C₀).C)) ∧
      b6m_chainQuotientMap _ (hg5_chain1 A.cells.edge (edgeChain 1 w)) =
        b6m_chainQuotientMap _ (loopCycle ℤ loop).1 :=
  appendix_closed_word_path_chain A w hγ

set_option maxHeartbeats 400000 in
/-- Covering homotopy lifting identifies the cellular class with the singular class of any such lift.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
theorem appendix_closed_word_representative (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1)
    (β : Path appendixBasepoint appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w)
    (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet)
    (hlift : ∀ s, (C₀).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (C₀).puncturedSurface) : (C₀).C))
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    hg8_H1map A.cells (Submodule.Quotient.mk z) =
      ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop) :=
  Proofs.appendix_closed_word_representative_aux A w hγ β hβ lift hlift loop hloop z hz

set_option maxHeartbeats 400000 in
example (A : AppendixCells) (w : Word)
    (hγ : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1)
    (β : Path appendixBasepoint appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = wordClass w)
    (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet)
    (hlift : ∀ s, (C₀).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (C₀).puncturedSurface) : (C₀).C))
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    hg8_H1map A.cells (Submodule.Quotient.mk z) =
      ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop) :=
  appendix_closed_word_representative A w hγ β hβ lift hlift loop hloop z hz

/-! ## Local targets from the proof split -/

/-- Pointwise projection commutes with an outgoing path followed by a returning path.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
theorem appendix_retrace_projects {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {a b : Y} (f : X → Y)
    (L : Path x y) (M : Path z y) (P Q : Path a b)
    (hL : ∀ s : unitInterval, f (L.toContinuousMap.toFun s) = P.toContinuousMap.toFun s)
    (hM : ∀ s : unitInterval, f (M.toContinuousMap.toFun s) = Q.toContinuousMap.toFun s)
    (s : unitInterval) :
    f ((L.trans M.symm).toContinuousMap.toFun s) = (P.trans Q.symm).toContinuousMap.toFun s :=
  Proofs.appendix_retrace_projects_aux f L M P Q hL hM s

example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {a b : Y} (f : X → Y)
    (L : Path x y) (M : Path z y) (P Q : Path a b)
    (hL : ∀ s : unitInterval, f (L.toContinuousMap.toFun s) = P.toContinuousMap.toFun s)
    (hM : ∀ s : unitInterval, f (M.toContinuousMap.toFun s) = Q.toContinuousMap.toFun s)
    (s : unitInterval) :
    f ((L.trans M.symm).toContinuousMap.toFun s) = (P.trans Q.symm).toContinuousMap.toFun s :=
  appendix_retrace_projects f L M P Q hL hM s

#print axioms appendix_retrace_projects
#print axioms Proofs.appendix_retrace_projects_aux

/-- Exchanging the two ordered arcs gives the inverse based class.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
theorem appendix_retrace_class_inv {X : Type} [TopologicalSpace X] {a b : X}
    (p q : Path a b) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p.symm)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm)))⁻¹ :=
  Proofs.appendix_retrace_class_inv_aux p q

example {X : Type} [TopologicalSpace X] {a b : X}
    (p q : Path a b) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans p.symm)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm)))⁻¹ :=
  appendix_retrace_class_inv p q

#print axioms appendix_retrace_class_inv
#print axioms Proofs.appendix_retrace_class_inv_aux

#print axioms appendix_closed_word_boundary
#print axioms Proofs.appendix_closed_word_boundary_aux

#print axioms appendix_closed_word_path_chain
#print axioms Proofs.appendix_closed_word_path_chain_aux

#print axioms appendix_closed_word_representative
#print axioms Proofs.appendix_closed_word_representative_aux

end HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord
