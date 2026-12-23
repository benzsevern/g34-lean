module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.AppendixCellsArcLift
public import HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWords
public import HodgeLean.Foundations.Program.CellularLoopPeriods

/-! # Ordered Appendix words and their signed cellular chains -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord

local notation "C₀" => markedPrintedCover printedCoverBase

/-- An ordered Appendix arc at a specified deck sheet.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
def regularEdge (i : Fin 20) (x : PrintedReflectionGroup) : hg2_Edge PrintedReflectionGroup 20 :=
  Sum.inr (Sum.inl (i, x))

example (i : Fin 20) (x : PrintedReflectionGroup) :
    hg2_src (C₀).root (regularEdge i x) = Sum.inl x := rfl

/-- A chronological word of Appendix slots. A true sign traverses the inverse lasso.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
abbrev Word := List (Fin 20 × Bool)

example : Word := [(3, false), (2, false)]

/-- The based class of a chronological word. Fundamental-group multiplication composes
the right factor first, so the list is reversed before taking the group product.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
def wordClass (w : Word) : FundamentalGroup (C₀).puncturedBase appendixBasepoint :=
  BasedCoverSignedWords.eval appendixBaseClasses w.reverse

example : wordClass [] = 1 := rfl

/-- The next deck sheet after traversing a signed lasso.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
def nextSheet (x : PrintedReflectionGroup) (letter : Fin 20 × Bool) :
    PrintedReflectionGroup :=
  x * (if letter.2 then ((C₀).root letter.1)⁻¹ else (C₀).root letter.1)

example (x : PrintedReflectionGroup) (i : Fin 20) :
    nextSheet x (i, false) = x * (C₀).root i := rfl

/-- Traverse the two regular arcs of each letter and add their signed edge generators.
For a negative letter the first arc is the rotated one, and the original arc is traversed back
on the sheet reached after that letter.
Source: G34 v1.5, §7, Lemma `lem:cocycle` and Figure `fig:delta` (checked against source). -/
def edgeChain (x : PrintedReflectionGroup) : Word → hg2_Edge PrintedReflectionGroup 20 →₀ ℤ
  | [] => 0
  | (i, inv) :: rest =>
    let y := nextSheet x (i, inv)
    let out := regularEdge (if inv then finRotate 20 i else i) x
    let back := regularEdge (if inv then i else finRotate 20 i) y
    (Finsupp.single out 1 - Finsupp.single back 1) + edgeChain y rest

example (x : PrintedReflectionGroup) : edgeChain x [] = 0 := rfl

end HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord
