module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TopAmendedBinders
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneFlatSupplyNecessity

/-! # Amended binders and full rank at Top's actual pins (checks)

Status of the pair "amended Φ binders + full rank of `d period`" after the Top amendment. The
amended `g34_retained_periodMap_rank` elaborates against the AFTER binders
(`g34_retained_periodMap_rank_of_amendedBinders`), so full rank is an output of the amended binders,
not a separate input. At Top's actual pins (`slitComparison`, `curvePeriodMarks`,
`jointAppendixCells`, unit germ), the amended binders are supplied from two named inputs, S2
and Top's binder `hCor47`, by
`G34PlaneFlatSupply.amended_completion_actual_of_S2`. So:

* `g34_amended_rank_actual_of_S2`: S2 and `hCor47` give a joint witness of the amended binders
  together with full rank of `d period` (`period := jointPeriodScaled hc hcells`).
* `actual_immersion_of_S2`: the same inputs give `ActualRetainedPeriodImmersion`.
* `before_vhs_fails_actual_of_S2` (falsifier side): at the same objects, the BEFORE
  `hperiod_compat_vhs` is false (`before_vhs_clash_actual` with the derived rank).
* `amended_rank_value`: the rank value of the amended `_rank` is `finrank Period`, evaluated.

No rank supplier beyond the binders is used; S2 and `hCor47` are not supplied here, so joint rank is
not claimed unconditionally. Assembly instrument: assumes the listed premises; it is not evidence
that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34TopAmendedBindersChecks

open G34RetainedMarkNonchoice

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Amended binders and full rank hold together at Top's actual pins, from S2 and `hCor47`.**
The checked form of "amended binders + full rank": the binders are exactly those of
`G34PlaneFlatSupply.amended_completion_actual_of_S2`, and nothing else enters.
The two hypotheses are the inputs of `G34PlaneFlatSupply.amended_completion_actual_of_S2`
(S2; Top's binder `hCor47` at the unit germ). The rank
conjunct is `g34_retained_periodMap_rank_of_amendedBinders`, i.e. the amended
`g34_retained_periodMap_rank` applied to the same conjuncts.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5;
`G34PlaneFlatSupply.amended_completion_actual_of_S2`,
`G34TopAmendedBinders.g34_retained_periodMap_rank_of_amendedBinders`. -/
theorem g34_amended_rank_actual_of_S2
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hS2 : ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (hCor47 : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩))) :
    ∃ (c : ℚ) (hc : c ≠ 0) (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
      (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e ∧
      ∃ t ∈ V ∩ (g34UnitGerm : Set Base),
        Module.finrank ℂ (LinearMap.range
          (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hc hcells) t : Base →ₗ[ℂ] Period)) =
          4 ^ 2 := by
  obtain ⟨c, hc, hcells, limitPeriod, chart, ψ, columns, e, h⟩ :=
    G34PlaneFlatSupply.amended_completion_actual_of_S2 principalPath hS2 hCor47
  exact ⟨c, hc, hcells, limitPeriod, chart, ψ, columns, e, h,
    G34TopAmendedBinders.g34_retained_periodMap_rank_of_amendedBinders _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The period supply from S2 and `hCor47`.** `ActualRetainedPeriodImmersion` follows from the
two inputs S2 and `hCor47`, through the amended binders and the amended `_rank`.
Source: `g34_amended_rank_actual_of_S2`,
`G34PlaneWitnessActual.witness_actual_yields_immersion`; G34 v1.5, §8.2, Proposition 8.5. -/
theorem actual_immersion_of_S2
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hS2 : ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (hCor47 : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩))) :
    G34PlaneWitnessActual.ActualRetainedPeriodImmersion := by
  obtain ⟨c, hc, hcells, limitPeriod, chart, ψ, columns, e, h, t, ht, hrank⟩ :=
    g34_amended_rank_actual_of_S2 principalPath hS2 hCor47
  refine G34PlaneWitnessActual.witness_actual_yields_immersion G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
    ⟨_, _, _, _, limitPeriod, _, principalPath, g34UnitGerm, chart, ψ, columns, e, h, t, ht, ?_⟩
  rw [hrank, Module.finrank_fin_fun]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Falsifier side: the BEFORE `hperiod_compat_vhs` fails at the same objects.** Under S2 and
`hCor47`, at the scale, marking and period of `g34_amended_rank_actual_of_S2`, the BEFORE text
of the plane binder (`Top.lean` before the amendment: the retained frame plane of `period` is the
untwisted VHS plane) is false: with the derived rank it would give `False` by
`G34PlaneFlatSupplyNecessity.before_vhs_clash_actual`. So the joint rank above uses the AFTER
text in an essential way.
Source: `g34_amended_rank_actual_of_S2`,
`G34PlaneFlatSupplyNecessity.before_vhs_clash_actual`. -/
theorem before_vhs_fails_actual_of_S2
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hS2 : ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (hCor47 : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩))) :
    ∃ (c : ℚ) (hc : c ≠ 0) (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c),
      ¬ (∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
        let b : boundary_punctured 17 := ⟨_, g34_hscale_unitGerm u hu⟩
        ∀ (hb : ∀ j, 0 < (b.val j).re),
        (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
            G34ActualJointMark.jointAppendixCells.leftEmbed ∘ₗ
            (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
            MarkedFullSlitMarking.printedUntwist 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) u =
          G34RetainedPeriodPin.printedInclusion
            (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
            (MarkedFullSlitMarking.chartPoint
              (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data) b hb)) →
        (LinearMap.range (G34RetainedPeriodPin.frame (G34JointPeriodScaled.jointPeriodScaled hc hcells)
            1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) u).toLinearMap).map
          (G34ActualJointMark.jointAppendixCells.leftEmbed ∘ₗ
            (marked_root_limit_chart true).symm.toLinearMap) =
        boundary_untwisted
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).variation
            (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).reference)
            (boundary_principalLift ⟨_, g34_hscale_unitGerm u hu⟩) 1 ⊓
          (marked_diagonal_operator
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)).eigenspace
            (hp_embed QuadraticAlgebra.omega)) := by
  obtain ⟨c, hc, hcells, _, _, _, _, _, _, t, ht, hrank⟩ :=
    g34_amended_rank_actual_of_S2 principalPath hS2 hCor47
  refine ⟨c, hc, hcells, fun hbefore ↦ ?_⟩
  refine G34PlaneFlatSupplyNecessity.before_vhs_clash_actual hc hcells principalPath hbefore t ht ?_
  rw [hrank, Module.finrank_fin_fun]

/-- Concrete value: the rank `4 ^ 2` that the amended `_rank` delivers is `finrank Period`, and it
is `16`, not `15` (the count a rank-deficient period would give).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5 (rank of
the period map equals `dim Period = 16`); `Module.finrank_fin_fun`. -/
theorem amended_rank_value : Module.finrank ℂ Period = 4 ^ 2 ∧ (4 ^ 2 : ℕ) = 16 ∧
    (4 ^ 2 : ℕ) ≠ 15 := by
  refine ⟨Module.finrank_fin_fun ℂ, by norm_num, by norm_num⟩

#print axioms g34_amended_rank_actual_of_S2
#print axioms actual_immersion_of_S2
#print axioms before_vhs_fails_actual_of_S2
#print axioms amended_rank_value

end HodgeLean.Foundations.Program.G34Native.G34TopAmendedBindersChecks
