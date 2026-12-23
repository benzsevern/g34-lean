module

public import HodgeLean.Papers.G34.Assembly.PrymSlitPinProofs

@[expose] public section

/-!
# The choice-free slit pin and its reference dual (Leray chain D, unit F′2)

- `prymSlitData` (definitions module): the slit datum on the Prym period VHS with the comparison
  `actualPeriodDualComparison`, built from unit F′1; no existential is read.
- `prymSlitPin`: the slit pin at `prymSlitData`. Its radius and anchor laws hold by `rfl`, and its
  flat quadratic action is `prymSlit_flat_action`.
- `prymSlit_reference_dual`: at `prymSlitPin`, the reference dual of the `hdual` binder is the
  identity reading, stated with `HEq` (the fibre of `PrymVHS` is `b2b_dual` only through the
  definition of `b2b_vhs`).

The variation field is definitional: it stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until
chain C supplies `gmFlatIso`. The field `variation := PrymVHS` reads its local system as the
Prym local system by definition; the sheaf clause of `lem:gm` is not claimed.

Scope: claimed, these definitions and the reference-dual law at the actual family. Not claimed:
the Leray pin and `hdual` there (unit F′3), the sheaf clause of `lem:gm` (chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

open MarkedPrintedUnitSlit (point select)
open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- The slit pin at the choice-free datum `prymSlitData`: radius and anchor by `rfl`
(`boundaryAnchor` and `referenceParameter` are both `boundary_cover 17 (fun _ ↦ i)`), flat
quadratic action `prymSlit_flat_action`. The variation field is definitional: it stands in for
`lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemmas 8.1–8.2 (checked against source);
`prymSlitData`, `prymSlit_flat_action`. -/
def prymSlitPin : G34SlitComparisonPin where
  data := prymSlitData
  radius_eq := rfl
  anchor_eq := rfl
  flat_quadratic_action := prymSlit_flat_action

set_option maxHeartbeats 400000 in
/-- At `prymSlitPin` the reference dual sends each fibre vector to itself, read as a functional
on the Prym periods (the tail of `G34ActualReferenceDual.actual_reference_dual_of_heq`, with the
comparison equal to `actualPeriodDualComparison` by definition).
Source: `G34ActualReferenceDual.precompose_h1_heq`,
`G34ActualReferenceDual.reference_lattice_mark_heq`,
`G34ActualReferenceDual.actualPeriodDualComparison_apply`. -/
theorem prymSlit_reference_dual_apply
    (x : (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data).variation.L.fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))) :
    g34_phi_actual_reference_dual prymSlitPin x =
      (show b2b_dual ((ActualPeriods).fiber
        (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))) from x) := by
  have hindex : index (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data) =
      select (point (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))
        (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data).reference_pos) := by
    apply congrArg (markedRootPlumbingSelector markedRootPlumbingExponent)
    apply Subtype.ext
    exact congrArg (fun r : ℝ ↦ fun j ↦
      (r : ℂ) * (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data)).val j)
      prymSlitPin.radius_eq
  have hz := heq_of_eq (G34ActualReferenceDual.actualPeriodDualComparison_apply
    (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))
    (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data).reference_pos
    (show b2b_dual ((ActualPeriods).fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))) from x))
  have he := G34ActualReferenceDual.precompose_h1_heq hindex
    (g34_phi_actual_reference_lattice_mark prymSlitPin)
    (MarkedActualRationalComparison.actualPeriodMark
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))
      (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data).reference_pos)
    (G34ActualReferenceDual.reference_lattice_mark_heq prymSlitPin) _ _ hz
  refine he.trans ?_
  exact (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans (LinearEquiv.symm_apply_apply _ _)

set_option maxHeartbeats 400000 in
/-- D2 at the choice-free pin: the reference dual of the `hdual` binder is the identity reading,
stated with `HEq` because the fibre of the Prym period VHS is the rational dual of the periods
only through the definition of `b2b_vhs`. The variation field of `prymSlitData` is definitional:
it stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source);
`prymSlit_reference_dual_apply`. -/
theorem prymSlit_reference_dual
    (y : (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data).variation.L.fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data))) :
    HEq (g34_phi_actual_reference_dual prymSlitPin y) y :=
  heq_of_eq (prymSlit_reference_dual_apply y)

#print axioms prymSlitPin
#print axioms prymSlit_reference_dual_apply
#print axioms prymSlit_reference_dual

end HodgeLean.Papers.G34.G34PrymSlitDatum
