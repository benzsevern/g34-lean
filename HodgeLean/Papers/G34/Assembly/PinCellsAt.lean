module

public import HodgeLean.Papers.G34.Assembly.LerayPinCells

@[expose] public section

/-!
# Curve and appendix pins at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R1 at `Φ`)

The statements of `LerayPinCells.lean` for a variable flat isomorphism `Φ` into the local system
of the slit datum (`rootData prymSlitPin.data`): `slitComparisonPinLeray` becomes
`PinAt Φ := pinTransfer prymSlitPin Φ`, `prymFlatIsoLeray` becomes `Φ`.

- `curvePeriodMarksAt Φ`, `appendixCellsAt Φ`: R1's choice-free marks and cells
  (`G34LerayPinCells.curvePeriodMarksPrym`, `.appendixCellsPrym`, which do not read the flat
  isomorphism) carried to `PinAt Φ` by unit G5a's `curvePinTransfer` and `appendixPinTransfer`;
  `jointAppendixCellsAt Φ` is `canonicalPin (appendixCellsAt Φ)`.

`Φ` stays a variable: no concrete flat isomorphism is unfolded. At `Φ := prymFlatIsoLeray` these
are R1's Leray definitions (checks module `JointPeriodAtChecks.lean`).

Scope: claimed, these definitions and their laws for every flat `Φ`. Not claimed: the existence
of chain C's `gmFlatIso` (unit W3), any conjunct of `AmendedTopBinders` (later modules of W2).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PinCellsAt

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferencePrymMotion (factorMark)
open G34PrymSlitDatum (prymSlitPin)
open G34LerayPinCells (curvePeriodMarksPrym appendixCellsPrym)

local notation "SDPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxHeartbeats 400000 in
/-- **The curve period marks at `PinAt Φ`**: `curvePeriodMarksPrym` carried along `Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualPinsGeoCells.curvePinTransfer`, `G34LerayPinCells.curvePeriodMarksPrym`. -/
def curvePeriodMarksAt : G34CurvePeriodMarkPin (PinAt Φ) :=
  G34ActualPinsGeoCells.curvePinTransfer prymSlitPin Φ curvePeriodMarksPrym

set_option maxHeartbeats 400000 in
/-- **The appendix cells at `PinAt Φ`**: `appendixCellsPrym` carried along `Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3, §8.1 Lemma 8.2 and Appendix A;
`G34ActualPinsGeoCells.appendixPinTransfer`, `G34LerayPinCells.appendixCellsPrym`. -/
def appendixCellsAt : G34PhiAppendixCellPin (PinAt Φ) (curvePeriodMarksAt Φ) :=
  G34ActualPinsGeoCells.appendixPinTransfer prymSlitPin Φ curvePeriodMarksPrym appendixCellsPrym

set_option maxHeartbeats 400000 in
/-- **The joint appendix cells at `PinAt Φ`**: `appendixCellsAt Φ` with its left mark read from
its own marking.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`G34ActualJointMark.canonicalPin`, `appendixCellsAt`. -/
def jointAppendixCellsAt : G34PhiAppendixCellPin (PinAt Φ) (curvePeriodMarksAt Φ) :=
  G34ActualJointMark.canonicalPin (appendixCellsAt Φ)

/-! ### Laws read from the definitions -/

/-- The curve marks at `PinAt Φ` are the factor marks.
Source: definitions of `curvePeriodMarksAt`, `curvePinTransfer`, `curvePeriodMarksPrym`. -/
theorem curvePeriodMarksAt_mark
    (e : ((markedPrintedGeometricPrymFamily).cover (index SDPrym)).C ≃ₜ
      ((markedPrintedGeometricPrymFamily).cover (index SDPrym)).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    (curvePeriodMarksAt Φ).mark e he = factorMark e he :=
  rfl

set_option maxHeartbeats 400000 in
/-- The marking of the joint appendix cells at `PinAt Φ` is `Φ` at the anchor followed by the
marking of `appendixCellsPrym`.
Source: `G34ActualJointMark.canonicalPin_marking`,
`G34ActualPinsGeoCells.appendixPinTransfer_marking`. -/
theorem jointAppendixCellsAt_marking :
    (jointAppendixCellsAt Φ).marking =
      (Φ.equiv (boundaryAnchor SDPrym)).trans appendixCellsPrym.marking :=
  (G34ActualJointMark.canonicalPin_marking (appendixCellsAt Φ)).trans
    (G34ActualPinsGeoCells.appendixPinTransfer_marking prymSlitPin Φ curvePeriodMarksPrym
      appendixCellsPrym)

set_option maxHeartbeats 400000 in
/-- The joint appendix cells at `PinAt Φ` have the cells `markedReferenceAppendixCellFamily`.
Source: `G34ActualJointMark.canonicalPin_cells`, `G34ActualPinsGeoCells.appendixPinTransfer_cells`. -/
theorem jointAppendixCellsAt_cells :
    (jointAppendixCellsAt Φ).cells = markedReferenceAppendixCellFamily :=
  (G34ActualJointMark.canonicalPin_cells (appendixCellsAt Φ)).trans
    (G34ActualPinsGeoCells.appendixPinTransfer_cells prymSlitPin Φ curvePeriodMarksPrym
      appendixCellsPrym)

end HodgeLean.Papers.G34.G34PinCellsAt

#print axioms HodgeLean.Papers.G34.G34PinCellsAt.curvePeriodMarksAt
#print axioms HodgeLean.Papers.G34.G34PinCellsAt.appendixCellsAt
#print axioms HodgeLean.Papers.G34.G34PinCellsAt.jointAppendixCellsAt
#print axioms HodgeLean.Papers.G34.G34PinCellsAt.curvePeriodMarksAt_mark
#print axioms HodgeLean.Papers.G34.G34PinCellsAt.jointAppendixCellsAt_marking
#print axioms HodgeLean.Papers.G34.G34PinCellsAt.jointAppendixCellsAt_cells
