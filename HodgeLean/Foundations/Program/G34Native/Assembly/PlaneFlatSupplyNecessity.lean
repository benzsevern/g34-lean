module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneFlatSupply

/-! # S2 is necessary for the completion at Top's actual pins (falsifier; exploratory)

 `G34PlaneFlatSupply.amended_completion_actual_of_S2` obtains `AmendedTopBinders` at Top's actual pins from
S2 and Top's binder `hCor47`. This file checks that neither is a vacuous or removable premise of that
route:

* `s2_of_amended_actual`: at the actual pins, for every scale `c ≠ 0` with
  `CellsReadsSlitForm jointAppendixCells c` and every `principalPath`, a joint witness of
  `AmendedTopBinders` (at `mark := jointRetainedMarkScaled hc`, `period := jointPeriodScaled hc
  hcells`, `positiveMark := flatPositiveMark principalPath jointAppendixCells`, the unit germ)
  gives S2. So without S2 the conclusion is not obtained at all, by this route or another: S2 is
  necessary. It specialises the forward half of
  `G34PlaneCompletionActual.amended_completion_iff_suppliers` (S2 is the second supplier) to the
  model-side suppliers that `amended_completion_actual_of_S2_of_cells` uses.
* `hCor47_of_amended_actual`: the same witness gives `hCor47` (its conjunct between `hgerm` and
  `han`).
* `amended_actual_iff_S2`: with the converse `amended_completion_actual_of_S2_of_cells`, at each
  such scale `AmendedTopBinders` holds for some witness if and only if S2 and `hCor47` hold.
* `before_vhs_clash_actual`: at the same objects, Top's BEFORE plane binder `hperiod_compat_vhs`
  and full rank of `d period` at one point give `False` (`phi_frame_model_clash` with this base's
  suppliers): the BEFORE text cannot replace the amended §2.2–2.7 on this route.

Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity

open G34RetainedMarkNonchoice G34ModelCoordinates G34ModelRetainedMark

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)

set_option maxHeartbeats 400000 in
/-- **`hCor47` is necessary at Top's actual pins.** Any joint witness of `AmendedTopBinders` at the
objects of `s2_of_amended_actual` gives Top's binder `hCor47` (`Top.lean:366-367`) at the unit
germ: it is the conjunct between `hgerm` and `han`.
Source: `G34PlaneWitnessActual.AmendedTopBinders` (the `hCor47` conjunct). -/
theorem hCor47_of_amended_actual {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (h : ∃ (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e) :
    ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) := by
  obtain ⟨_, _, _, _, _, hb⟩ := h
  exact hb.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **S2 is necessary at Top's actual pins.** At `slitComparison`, `curvePeriodMarks`,
`jointAppendixCells`, `g34Winding`, `retainedSeed`, `mark := jointRetainedMarkScaled hc`,
`period := jointPeriodScaled hc hcells`, `positiveMark := flatPositiveMark principalPath
jointAppendixCells` and the unit germ, any joint witness of `AmendedTopBinders` yields S2 (the
hypothesis `hS2` of `G34PlaneFlatSupply.amended_completion_actual_of_S2`): every function meeting
the §2.2 plane equation differs from `K_u` near `0` by a function analytic at `0`.
Source: `G34PlaneCompletionActual.amended_completion_iff_suppliers` (forward half, second
supplier), with the model-side suppliers of
`G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells`. -/
theorem s2_of_amended_actual {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (h : ∃ (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e) :
    ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)) :=
  fun L hL ↦
    ((G34PlaneCompletionActual.amended_completion_iff_suppliers _ _ _ _
      G34ActualWinding.g34Winding_positive
      (G34PlaneWitnessActual.actual_hdual _ rfl)
      (G34PlaneWitnessActual.actual_hperiod _ _ rfl HEq.rfl)
      (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
      _ _ (jointRetainedMarkScaled_quadratic hc) (jointRetainedMarkScaled_polarization hc hcells)
      _ (G34JointPeriodScaled.jointPeriodScaled_mapsTo hc hcells)
      (G34JointPeriodScaled.jointPeriodScaled_filtration hc hcells)
      _ principalPath g34UnitGerm g34UnitGerm_zero
      (hCor47_of_amended_actual hc hcells principalPath h)
      (G34JointPeriodAnalytic.jointPeriodScaled_analytic hc hcells) g34_hscale_unitGerm
      (G34FlatPositiveMark.flat_hperiod_compat_marking principalPath _)).mp h L hL).2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **At Top's actual pins, `AmendedTopBinders` is equivalent to S2 and `hCor47`.** For every
scale `c ≠ 0` with `CellsReadsSlitForm jointAppendixCells c` and every `principalPath`, a joint
witness of `AmendedTopBinders` (same objects as `s2_of_amended_actual`) exists if and only if S2
and Top's binder `hCor47` at the unit germ both hold.
Source: `s2_of_amended_actual`, `hCor47_of_amended_actual`,
`G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells`. -/
theorem amended_actual_iff_S2 {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison) :
    (∃ (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e) ↔
    ((∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u))) ∧
      (∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))) :=
  ⟨fun h ↦ ⟨s2_of_amended_actual hc hcells principalPath h,
      hCor47_of_amended_actual hc hcells principalPath h⟩,
    fun h ↦ G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells hc hcells principalPath
      h.1 h.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The BEFORE plane binder clashes at Top's actual pins.** At the objects of
`s2_of_amended_actual`, Top's BEFORE text of the §2.2 binder (`hperiod_compat_vhs`: the retained
frame plane of `period` equals the untwisted VHS plane `boundary_untwisted … ⊓ E`; text of
`Assembly/Top.lean:380-390`) together with full rank of `d period` at one point
`t₀ ∈ V ∩ germ` gives `False`. Every other binder that `phi_frame_model_clash` needs is its
supplier on this base. So the route that ends in `amended_completion_actual_of_S2` cannot be run
with the BEFORE binder in place of the amended §2.2–2.7 (the clash returns). Full rank at `t₀` is a
hypothesis: no supplier of it at `jointPeriodScaled` is on this base.
Source: `G34PlaneAmendmentJointWitness.phi_frame_model_clash`, with the model-side suppliers of
`G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells`. -/
theorem before_vhs_clash_actual {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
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
          (hp_embed QuadraticAlgebra.omega))
    (t₀ : Base) (ht₀ : t₀ ∈ V ∩ (g34UnitGerm : Set Base))
    (hrank : Module.finrank ℂ (LinearMap.range
        (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hc hcells) t₀ : Base →ₗ[ℂ] Period)) =
      Module.finrank ℂ Period) :
    False :=
  G34PlaneAmendmentJointWitness.phi_frame_model_clash _ _ _ _
    G34ActualWinding.g34Winding_positive
    (G34PlaneWitnessActual.actual_hdual _ rfl)
    (G34PlaneWitnessActual.actual_hperiod _ _ rfl HEq.rfl)
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
    _ (jointRetainedMarkScaled hc) (jointRetainedMarkScaled_polarization hc hcells)
    _ (G34JointPeriodScaled.jointPeriodScaled_filtration hc hcells)
    _ principalPath g34UnitGerm
    (G34JointPeriodAnalytic.jointPeriodScaled_analytic hc hcells) g34_hscale_unitGerm
    (G34FlatPositiveMark.flat_hperiod_compat_marking principalPath _) hperiod_compat_vhs
    t₀ ht₀ hrank

end HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity

#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity.hCor47_of_amended_actual
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity.s2_of_amended_actual
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity.amended_actual_iff_S2
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupplyNecessity.before_vhs_clash_actual
