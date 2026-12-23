module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoCellsProofs

@[expose] public section

/-!
# Curve and appendix pins at the geometric slit pin (Leray chain S, unit G5a)

Unit G3 carried the chosen slit pin `G34ActualPins.slitComparison` along the flat isomorphism
`Ψ' = slitPrymFlatIso` to `slitComparisonPinGeo = pinTransfer slitComparison Ψ'`. This file carries
the two pins that sit over a slit pin, generically over any slit pin `P` and any flat isomorphism
`Φ : L' ≅ (rootData P.data).variation.L`, and instantiates them once at `Ψ'`:

- `marked_diagonal_operator_dataTransfer`: the diagonal operator of `dataTransfer D Φ` is the
  operator of `D` conjugated by `Φ_ref ⊗ ℂ`; `eigenspace_dataTransfer` and `eigenspaceTransfer`:
  hence `Φ_ref ⊗ ℂ` maps each eigenspace of the carried operator onto that of `D`.
- `curvePinTransfer` (in `ActualPinsGeoCellsDefs`): same marks, retyped over the carried pin.
- `appendixPinTransfer`: same cells, endpoint comparison, endpoint law and compact columns; the left
  mark is followed by `eigenspaceTransfer⁻¹`. Its marking is `Φ_ref` followed by the old marking
  (`appendixPinTransfer_marking`, by definition).
- Instances at the geometric pin: `curvePeriodMarksGeo`, `appendixCellsGeo`, and
  `jointAppendixCellsGeo = canonicalPin appendixCellsGeo`.

Scope: definitions and their transport laws. Every law here reads only the fields `pinTransfer`
and `dataTransfer` copy or conjugate; no conjunct of the final is moved, and the old pins and every
file that names them are unchanged. Not claimed: any conjunct of `AmendedTopBinders` at the new
pins (units G5b–G5h) or the sibling final (unit G5i). Assembly instrument: assumes the listed
premises.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.WeilHermitian
open scoped TensorProduct

namespace HodgeLean.Papers.G34.G34ActualPinsGeoCells

open G34ActualPinsGeo

/-- **The diagonal operator of a carried datum is the conjugated operator**: for
`Φ : L' ≅ D.variation.L`, `J(dataTransfer D Φ) = (Φ_ref ⊗ ℂ)⁻¹ ∘ J(D) ∘ (Φ_ref ⊗ ℂ)`, since the
carried comparison is `D.compare ∘ Φ_ref` and scalar extension respects composition.
Source: `marked_diagonal_operator` (G34 v1.5, §2.1 and Lemma 3.3, as cited at the definition);
`dataTransfer`, `transferCompare`; Mathlib `LinearMap.baseChange_comp`. -/
theorem marked_diagonal_operator_dataTransfer {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    marked_diagonal_operator (dataTransfer D Φ) =
      (diagonalFlatEquiv D Φ).symm.toLinearMap ∘ₗ marked_diagonal_operator D ∘ₗ
        (diagonalFlatEquiv D Φ).toLinearMap :=
  marked_diagonal_operator_dataTransfer_aux D Φ

example {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s) :
    marked_diagonal_operator (dataTransfer D (d1_LocalSystem.FlatIso.refl _)) =
      (diagonalFlatEquiv D (d1_LocalSystem.FlatIso.refl _)).symm.toLinearMap ∘ₗ
        marked_diagonal_operator D ∘ₗ (diagonalFlatEquiv D (d1_LocalSystem.FlatIso.refl _)).toLinearMap :=
  marked_diagonal_operator_dataTransfer D _

/-- `Φ_ref ⊗ ℂ` maps the `μ`-eigenspace of the carried diagonal operator onto the `μ`-eigenspace of
the diagonal operator of `D`.
Source: `marked_diagonal_operator_dataTransfer`; Mathlib `Module.End.mem_eigenspace_iff`,
`Submodule.mem_map_equiv`. -/
theorem eigenspace_dataTransfer {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) (μ : ℂ) :
    ((marked_diagonal_operator (dataTransfer D Φ)).eigenspace μ).map
        ((diagonalFlatEquiv D Φ : _ ≃ₗ[ℂ] _) : _ →ₗ[ℂ] _) =
      (marked_diagonal_operator D).eigenspace μ :=
  eigenspace_dataTransfer_aux D Φ μ

/-- The induced equivalence of eigenspaces `E_μ(dataTransfer D Φ) ≃ E_μ(D)`, the restriction of
`Φ_ref ⊗ ℂ`.
Source: `eigenspace_dataTransfer`; Mathlib `LinearEquiv.ofSubmodules`. -/
def eigenspaceTransfer {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) (μ : ℂ) :
    (marked_diagonal_operator (dataTransfer D Φ)).eigenspace μ ≃ₗ[ℂ]
      (marked_diagonal_operator D).eigenspace μ :=
  (diagonalFlatEquiv D Φ).ofSubmodules _ _ (eigenspace_dataTransfer D Φ μ)

/-- `eigenspaceTransfer` is `Φ_ref ⊗ ℂ` on the underlying vectors.
Source: definition of `eigenspaceTransfer`; Mathlib `LinearEquiv.ofSubmodules_apply`. -/
theorem eigenspaceTransfer_apply {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) (μ : ℂ)
    (x : (marked_diagonal_operator (dataTransfer D Φ)).eigenspace μ) :
    ((eigenspaceTransfer D Φ μ x : (marked_diagonal_operator D).eigenspace μ) :
        (marked_diagonal_variation D).L.cFiber (e1_cover D.reference)) =
      diagonalFlatEquiv D Φ x :=
  rfl

/-- The carried curve pin has the marks of `c`.
Source: definition of `curvePinTransfer`. -/
theorem curvePinTransfer_mark (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) : (curvePinTransfer P Φ c).mark = c.mark :=
  rfl

set_option maxHeartbeats 400000 in
/-- The left mark of the carried appendix pin: the left mark of `p` followed by
`eigenspaceTransfer⁻¹`, into the `ω`-eigenspace of the diagonal operator of the carried root datum.
Source: `eigenspaceTransfer`; `G34PhiAppendixCellPin.leftMark` (G34 v1.5, §8.1, Lemma 8.2 and
Appendix A, as cited at the structure in `Assembly/PeriodMap.lean`). -/
def appendixLeftMark (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ]
      (marked_diagonal_operator (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data)).eigenspace
        (hp_embed QuadraticAlgebra.omega) :=
  p.leftMark.trans
    (eigenspaceTransfer (MarkedPhiPoweredTransportSplit.rootData P.data) Φ
      (hp_embed QuadraticAlgebra.omega)).symm

set_option maxHeartbeats 400000 in
/-- **An appendix cell pin carried to `pinTransfer P Φ`.** Cells, endpoint comparison, endpoint
law and compact columns are copied (they read the selected cover index, the anchor, the radius
and the curve marks, which the carried pins keep); the left mark is followed by
`eigenspaceTransfer⁻¹` into the `ω`-eigenspace of the carried diagonal operator.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and Appendix A
(as cited at the structure `G34PhiAppendixCellPin` in `Assembly/PeriodMap.lean`, from the supplier
docstring); `pinTransfer`, `curvePinTransfer`, `eigenspaceTransfer`. -/
def appendixPinTransfer (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    G34PhiAppendixCellPin (pinTransfer P Φ) (curvePinTransfer P Φ c) where
  cells := p.cells
  leftMark := appendixLeftMark P Φ c p
  endpointComparison := p.endpointComparison
  endpointQuadratic := endpointQuadratic_of_index_eq (index_pinTransfer P Φ) p.endpointComparison
    p.endpointComparison HEq.rfl p.endpointQuadratic
  compactColumns := fun j lift i ↦ compactColumns_of_index_eq (index_pinTransfer P Φ) p.cells
    p.endpointComparison p.endpointComparison HEq.rfl
    (MarkedReferenceMeridianGeometry.atAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)
      P.radius_eq P.anchor_eq lift)
    (MarkedReferenceMeridianGeometry.atAnchor
      (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data)
      (pinTransfer P Φ).radius_eq (pinTransfer P Φ).anchor_eq lift)
    (atAnchor_heq _ _ _ _ _ _ lift) c.mark (curvePinTransfer P Φ c).mark HEq.rfl j i
    (p.compactColumns j lift i)

example (P : G34SlitComparisonPin) (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    G34PhiAppendixCellPin (pinTransfer P (d1_LocalSystem.FlatIso.refl _))
      (curvePinTransfer P _ c) :=
  appendixPinTransfer P _ c p

/-- The carried appendix pin has the cells of `p`.
Source: definition of `appendixPinTransfer`. -/
theorem appendixPinTransfer_cells (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    (appendixPinTransfer P Φ c p).cells = p.cells :=
  rfl

/-- The carried appendix pin has the endpoint comparison of `p`.
Source: definition of `appendixPinTransfer`. -/
theorem appendixPinTransfer_endpointComparison (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    (appendixPinTransfer P Φ c p).endpointComparison = p.endpointComparison :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The marking of the carried appendix pin is `Φ_ref` followed by the marking of `p`**, since
the carried comparison at the reference is `compare ∘ Φ_ref` and the cells and endpoint
comparison are copied.
Source: definitions of `G34PhiAppendixCellPin.marking`, `appendixPinTransfer`, `pinTransfer`,
`transferCompare`. -/
theorem appendixPinTransfer_marking (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c) :
    (appendixPinTransfer P Φ c p).marking =
      (Φ.equiv (MarkedReferencePrymEndpoint.boundaryAnchor
        (MarkedPhiPoweredTransportSplit.rootData P.data))).trans p.marking :=
  rfl

/-! ### The instances at the geometric slit pin -/

set_option maxHeartbeats 400000 in
/-- **The curve period marks at the geometric slit pin**: `G34ActualPins.curvePeriodMarks` carried
along `Ψ'`.
Source: `curvePinTransfer`, `slitPrymFlatIso` (G34 v1.5, §8.1, Lemma 8.2, as cited at
`G34ActualPins.curvePeriodMarks`). -/
def curvePeriodMarksGeo : G34CurvePeriodMarkPin slitComparisonPinGeo :=
  curvePinTransfer G34ActualPins.slitComparison slitPrymFlatIso G34ActualPins.curvePeriodMarks

set_option maxHeartbeats 400000 in
/-- **The appendix cells at the geometric slit pin**: `G34ActualAppendixPin.appendixCells` carried
along `Ψ'`.
Source: `appendixPinTransfer`, `slitPrymFlatIso` (G34 v1.5, §8.1, Lemma 8.2 and Appendix A, as cited
at `G34ActualAppendixPin.appendixCells`). -/
def appendixCellsGeo : G34PhiAppendixCellPin slitComparisonPinGeo curvePeriodMarksGeo :=
  appendixPinTransfer G34ActualPins.slitComparison slitPrymFlatIso G34ActualPins.curvePeriodMarks
    G34ActualAppendixPin.appendixCells

set_option maxHeartbeats 400000 in
/-- **The joint appendix cells at the geometric slit pin**: `appendixCellsGeo` with its left mark
read from its own marking.
Source: `G34ActualJointMark.canonicalPin`, `appendixCellsGeo`. -/
def jointAppendixCellsGeo : G34PhiAppendixCellPin slitComparisonPinGeo curvePeriodMarksGeo :=
  G34ActualJointMark.canonicalPin appendixCellsGeo

set_option maxHeartbeats 400000 in
/-- The marking of the joint appendix cells at the geometric pin is `Ψ'_ref` followed by the
marking of the old appendix cells.
Source: `G34ActualJointMark.canonicalPin_marking`, `appendixPinTransfer_marking`. -/
theorem jointAppendixCellsGeo_marking :
    jointAppendixCellsGeo.marking =
      (slitPrymFlatIso.equiv (MarkedReferencePrymEndpoint.boundaryAnchor
        (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data))).trans
        G34ActualAppendixPin.appendixCells.marking :=
  (G34ActualJointMark.canonicalPin_marking appendixCellsGeo).trans
    (appendixPinTransfer_marking G34ActualPins.slitComparison slitPrymFlatIso
      G34ActualPins.curvePeriodMarks G34ActualAppendixPin.appendixCells)

set_option maxHeartbeats 400000 in
/-- The joint appendix cells at the geometric pin have the cells `markedReferenceAppendixCellFamily`.
Source: `G34ActualAppendixPin.appendixCells_cells`, `appendixPinTransfer_cells`. -/
theorem jointAppendixCellsGeo_cells :
    jointAppendixCellsGeo.cells = markedReferenceAppendixCellFamily :=
  (G34ActualJointMark.canonicalPin_cells appendixCellsGeo).trans
    ((appendixPinTransfer_cells G34ActualPins.slitComparison slitPrymFlatIso
      G34ActualPins.curvePeriodMarks G34ActualAppendixPin.appendixCells).trans
      G34ActualAppendixPin.appendixCells_cells)

end HodgeLean.Papers.G34.G34ActualPinsGeoCells

#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.marked_diagonal_operator_dataTransfer
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.eigenspace_dataTransfer
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.eigenspaceTransfer
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.appendixPinTransfer
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.appendixPinTransfer_marking
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.curvePeriodMarksGeo
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.appendixCellsGeo
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.jointAppendixCellsGeo
#print axioms HodgeLean.Papers.G34.G34ActualPinsGeoCells.jointAppendixCellsGeo_marking
