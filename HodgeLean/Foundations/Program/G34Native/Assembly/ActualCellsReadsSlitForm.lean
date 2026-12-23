module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualEndpointPolarization
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualJointMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.BasePrymCellsForm
public import HodgeLean.Foundations.Program.G34Native.Assembly.RetainedMarkNonchoice

/-! # The cells premise at the joint pin (unit FM-5c)

Unit FM-5c. The marking of `jointAppendixCells` is
`rationalCoordinates ∘ endpointComparison ∘ compare ref`, and each of the three maps carries its
polarization form to the next one:

1. `compare ref`: the field `compare_polarization` of the slit datum (scale `1`);
2. `endpointComparison`: FM-5a, `G34ActualAppendixPin.endpointComparison_polarization` (scale `1`);
3. `rationalCoordinates`: FM-5b, `G34BasePrymCellsForm.basePrym_reads_cellsForm` (scale `c ≠ 0`).

So `CellsReadsSlitForm jointAppendixCells c` holds with FM-5b's witness `c`, and by
`G34RetainedMarkNonchoiceChecks.cellsReadsSlitForm_scale_unique` that `c` is the only scale.
Consumer: the `hcells` argument of `jointRetainedMarkScaled_polarization` (Top's `hpol`), and of
`jointPeriodScaled_mapsTo`, `jointPeriodScaled_filtration`, `jointPeriodScaled_analytic`.
Implication from FM-5a and FM-5b; no new geometric input. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualCellsReadsSlitForm

open G34RetainedMarkNonchoice
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "SD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
local notation "ref" => boundaryAnchor SD
set_option quotPrecheck false in
local notation "L" => (SD).variation.L

set_option maxHeartbeats 400000 in
/-- The marking of `jointAppendixCells`, unfolded: the reference comparison, then the endpoint
comparison of `G34ActualAppendixPin.appendixCells`, then the rational Appendix A coordinates.
Source: the definitions of `G34PhiAppendixCellPin.marking`, `jointAppendixCells` and
`G34ActualAppendixPin.appendixCells`. -/
theorem jointAppendixCells_marking_apply (v : (L).fiber ref) :
    G34ActualJointMark.jointAppendixCells.marking v =
      G34ActualJointMark.jointAppendixCells.rationalCoordinates
        (G34ActualAppendixPin.endpointComparison ((SD).compare ref (SD).reference_pos v)) :=
  rfl

example (v : (L).fiber ref) :
    G34ActualJointMark.jointAppendixCells.marking v =
      G34ActualJointMark.jointAppendixCells.rationalCoordinates
        (G34ActualAppendixPin.endpointComparison ((SD).compare ref (SD).reference_pos v)) :=
  jointAppendixCells_marking_apply v

set_option maxHeartbeats 400000 in
/-- FM-5c: the marking of the joint appendix pin reads the slit polarization at the reference as
a nonzero rational multiple `c` of the `ϑ`-coefficient of the cells' form. The scale `c` is the
witness of `basePrym_reads_cellsForm` (it is unique by `cellsReadsSlitForm_scale_unique`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §7, Proposition 7.1 (Hermitian form `= c h`,
`c ∈ ℚˣ`, `K`-linear branch) and Lemma 7.2 (`h = ϑ𝒮`) (checked against source);
`compare_polarization`, `endpointComparison_polarization` (FM-5a), `basePrym_reads_cellsForm`
(FM-5b). -/
theorem jointAppendixCells_cellsReadsSlitForm :
    ∃ c : ℚ, c ≠ 0 ∧ CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c := by
  obtain ⟨c, hc, hbase⟩ :=
    G34BasePrymCellsForm.basePrym_reads_cellsForm G34ActualJointMark.jointAppendixCells
  refine ⟨c, hc, fun v v' ↦ ?_⟩
  rw [jointAppendixCells_marking_apply, jointAppendixCells_marking_apply]
  have h1 := (SD).compare_polarization ref (SD).reference_pos v v'
  have h2 := G34ActualAppendixPin.endpointComparison_polarization
    ((SD).compare ref (SD).reference_pos v) ((SD).compare ref (SD).reference_pos v')
  have h3 := hbase (G34ActualAppendixPin.endpointComparison ((SD).compare ref (SD).reference_pos v))
    (G34ActualAppendixPin.endpointComparison ((SD).compare ref (SD).reference_pos v'))
  exact h1.trans (h2.trans h3)

example : ∃ c : ℚ, c ≠ 0 ∧ CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c :=
  jointAppendixCells_cellsReadsSlitForm

#print axioms jointAppendixCells_cellsReadsSlitForm

end HodgeLean.Foundations.Program.G34Native.G34ActualCellsReadsSlitForm
