module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneChartTransition
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentCompletionActual

/-! # S1 and S3 of `amended_completion_of_suppliers` through the chart transition (exploratory)

Base: `amended_completion_of_suppliers` (`PlaneAmendmentCompletionActual`).

Here `period` and `limitPeriod` are two affine charts of one plane. On
the overlap the transition is the Möbius map `mobius g` of `PlaneChartTransition`, analytic with
injective derivative. This file turns that into S1 and S3:

* `LocalPlaneTransition period limitPeriod S`: near each point of `S`, one fixed automorphism `g`
  of `Block × Block` and one fixed linear automorphism `σ` of the matrix space carry the paper
  graph of `σ (period t)` to the paper graph of `limitPeriod t`.
* `analyticAt_of_transition`, `ker_fderiv_eq_of_transition`: at a point where `period` is analytic
  and the transition holds, `limitPeriod` is analytic and `d period`, `d limitPeriod` have the same
  kernel.
* `suppliers_S1_S3_of_transition`: S1 and S3 on `V ∩ germ` from `han` and the transition.
* `amended_completion_of_S2_of_transition`: Top's model-side binders, S2 and the transition give
  `AmendedTopBinders` (through `amended_completion_of_suppliers`, gate names unchanged).

**Why the transition is a hypothesis here.** At Top's binders the only link between `period u` and
the §2.2 plane is `top_transported_eq_model_isometric`: the transported Hodge plane is
`Ψ_ρ(u) (weil_period_F (period u))` with `ρ(u) = τ_u ∘ compare_b⁻¹ ∘ mark_t`. Top's `mark` is a
pointwise choice (`Marking seed` is a function of `t` with only pointwise laws `hJ`, `hpol`,
`filtration_eq`), so `ρ(u)`, and with it the transition, may jump with `u`. A locally constant `ρ`
(a flat marking) gives the transition with fixed `g`. Assembly instrument: assumes the listed
premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open G34PlaneChartTransition (graphOf mobius denom)
open G34PlaneCompletionActual (VhsPlaneEq LimitPeriodSuppliers)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Braid" =>
  FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The local transition and its consequences -/

/-- **One plane, two charts, with a locally fixed transition.** Near each point `u` of `S`, a fixed
automorphism `g` of `Block × Block` and a fixed linear automorphism `σ` of the matrix space carry
the paper graph of `σ (period t)` to the paper graph of `limitPeriod t` (the graph `{(Z y, y)}`
of `graphOf`). `σ` absorbs the coordinate change on the model side (the identity or the
transpose, depending on the eigenspace the paper chart reads). -/
def LocalPlaneTransition (period limitPeriod : Base → Period) (S : Set Base) : Prop :=
  ∀ u ∈ S, ∃ (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat),
    ∀ᶠ t in 𝓝 u, graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (σ (wtr_toMat 4 (period t)))).map g.toLinearMap

/-- The chart transition read in flattened coordinates. -/
def transitionMap (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat) (z : Period) :
    Period :=
  G34PlaneWitnessTop.ofMatCL (mobius g (σ (G34PlaneWitnessTop.toMatCL z)))

set_option maxHeartbeats 400000 in
/-- Under the transition, `limitPeriod` is the chart transition of `period` near `u`, and `period u`
lies in the overlap.
Source: `G34PlaneChartTransition.isUnit_of_map_graphOf`. -/
theorem eventuallyEq_transitionMap (period limitPeriod : Base → Period)
    (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat) (u : Base)
    (hev : ∀ᶠ t in 𝓝 u, graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (σ (wtr_toMat 4 (period t)))).map g.toLinearMap) :
    IsUnit (denom g (σ (wtr_toMat 4 (period u)))) ∧
      limitPeriod =ᶠ[𝓝 u] fun t ↦ transitionMap g σ (period t) := by
  refine ⟨(G34PlaneChartTransition.isUnit_of_map_graphOf g _ _ hev.self_of_nhds.symm).1, ?_⟩
  filter_upwards [hev] with t ht
  have h := (G34PlaneChartTransition.isUnit_of_map_graphOf g _ _ ht.symm).2
  apply G34PlaneWitnessTop.ofMatL.symm.injective
  change wtr_toMat 4 (limitPeriod t) = G34PlaneWitnessTop.ofMatL.symm
    (G34PlaneWitnessTop.ofMatL (mobius g (σ (wtr_toMat 4 (period t)))))
  rw [LinearEquiv.symm_apply_apply]
  exact h

set_option maxHeartbeats 400000 in
/-- The derivative of the transition composite. -/
theorem hasFDerivAt_transitionMap (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat)
    (z : Period) (hz : IsUnit (denom g (σ (G34PlaneWitnessTop.toMatCL z)))) :
    HasFDerivAt (transitionMap g σ)
      (G34PlaneWitnessTop.ofMatCL.comp ((fderiv ℂ (mobius g) (σ (G34PlaneWitnessTop.toMatCL z))).comp
        ((σ : Mat →L[ℂ] Mat).comp G34PlaneWitnessTop.toMatCL))) z := by
  have h1 : HasFDerivAt (fun w : Period ↦ σ (G34PlaneWitnessTop.toMatCL w))
      ((σ : Mat →L[ℂ] Mat).comp G34PlaneWitnessTop.toMatCL) z :=
    ((σ : Mat →L[ℂ] Mat).comp G34PlaneWitnessTop.toMatCL).hasFDerivAt
  have h2 := (G34PlaneChartTransition.analyticAt_mobius g _ hz).differentiableAt.hasFDerivAt
  have h3 := HasFDerivAt.comp (g := mobius g) (f := fun w : Period ↦ σ (G34PlaneWitnessTop.toMatCL w))
    z h2 h1
  exact G34PlaneWitnessTop.ofMatCL.hasFDerivAt.comp z h3

/-- The transition composite is analytic on the overlap. -/
theorem analyticAt_transitionMap (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat)
    (z : Period) (hz : IsUnit (denom g (σ (G34PlaneWitnessTop.toMatCL z)))) :
    AnalyticAt ℂ (transitionMap g σ) z := by
  have h1 : AnalyticAt ℂ (fun w : Period ↦ σ (G34PlaneWitnessTop.toMatCL w)) z :=
    ((σ : Mat →L[ℂ] Mat).comp G34PlaneWitnessTop.toMatCL).analyticAt z
  have h2 := AnalyticAt.comp (g := mobius g) (f := fun w : Period ↦ σ (G34PlaneWitnessTop.toMatCL w))
    (G34PlaneChartTransition.analyticAt_mobius g _ hz) h1
  exact (G34PlaneWitnessTop.ofMatCL.analyticAt _).comp h2

set_option maxHeartbeats 400000 in
/-- **S1 at a point, from the transition.** If `period` is analytic at `u` and the transition holds
near `u`, then `limitPeriod` is analytic at `u`.
Source: `eventuallyEq_transitionMap`, `G34PlaneChartTransition.analyticAt_mobius`. -/
theorem analyticAt_of_transition (period limitPeriod : Base → Period)
    (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat) (u : Base)
    (hP : AnalyticAt ℂ period u)
    (hev : ∀ᶠ t in 𝓝 u, graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (σ (wtr_toMat 4 (period t)))).map g.toLinearMap) :
    AnalyticAt ℂ limitPeriod u := by
  obtain ⟨hu, hL⟩ := eventuallyEq_transitionMap period limitPeriod g σ u hev
  have hT : AnalyticAt ℂ (transitionMap g σ) (period u) := analyticAt_transitionMap g σ _ hu
  have hc := AnalyticAt.comp (g := transitionMap g σ) (f := period) hT hP
  exact hc.congr hL.symm

set_option maxHeartbeats 400000 in
/-- **S3 at a point, from the transition.** If `period` is differentiable at `u` and the transition
holds near `u`, then `d period` and `d limitPeriod` have the same kernel at `u`: the derivative of
the transition is injective.
Source: `hasFDerivAt_transitionMap`, `G34PlaneChartTransition.fderiv_mobius_injective`. -/
theorem ker_fderiv_eq_of_transition (period limitPeriod : Base → Period)
    (g : (Block × Block) ≃ₗ[ℂ] (Block × Block)) (σ : Mat ≃L[ℂ] Mat) (u : Base)
    (hP : DifferentiableAt ℂ period u)
    (hev : ∀ᶠ t in 𝓝 u, graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (σ (wtr_toMat 4 (period t)))).map g.toLinearMap) :
    LinearMap.ker (fderiv ℂ period u : Base →ₗ[ℂ] Period) =
      LinearMap.ker (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period) := by
  obtain ⟨hu, hL⟩ := eventuallyEq_transitionMap period limitPeriod g σ u hev
  have hcomp := (hasFDerivAt_transitionMap g σ (period u) hu).comp u hP.hasFDerivAt
  have hfd : fderiv ℂ limitPeriod u = _ := hL.fderiv_eq.trans hcomp.fderiv
  have hinj : Function.Injective
      (fderiv ℂ (mobius g) (σ (G34PlaneWitnessTop.toMatCL (period u)))) :=
    G34PlaneChartTransition.fderiv_mobius_injective g _ hu
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfd,
    ContinuousLinearMap.comp_apply]
  have hof : Function.Injective G34PlaneWitnessTop.ofMatCL := G34PlaneWitnessTop.ofMatL.injective
  have hto : Function.Injective G34PlaneWitnessTop.toMatCL :=
    G34PlaneWitnessTop.ofMatL.symm.injective
  rw [map_eq_zero_iff _ hof, map_eq_zero_iff _ hinj, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.map_eq_zero_iff, map_eq_zero_iff _ hto]

set_option maxHeartbeats 400000 in
/-- **S1 and S3 from `han` and the transition.** On an open set `S` where `period` is analytic and
the transition holds, `limitPeriod` is differentiable (S1) and the kernels of the derivatives agree
(S3). -/
theorem suppliers_S1_S3_of_transition (period limitPeriod : Base → Period) (S : Set Base)
    (han : AnalyticOnNhd ℂ period S) (htr : LocalPlaneTransition period limitPeriod S) :
    (∀ u ∈ S, DifferentiableAt ℂ limitPeriod u) ∧
    (∀ u ∈ S, LinearMap.ker (fderiv ℂ period u : Base →ₗ[ℂ] Period) =
      LinearMap.ker (fderiv ℂ limitPeriod u : Base →ₗ[ℂ] Period)) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨g, σ, hev⟩ := htr u hu
    exact (analyticAt_of_transition period limitPeriod g σ u (han u hu) hev).differentiableAt
  · obtain ⟨g, σ, hev⟩ := htr u hu
    exact ker_fderiv_eq_of_transition period limitPeriod g σ u (han u hu).differentiableAt hev

section Completion

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) from S2 and the chart transition, at Top's constants.** Hypotheses: Top's model-side
binders as written (those of `amended_completion_of_suppliers`), the supplier S2 (analytic
extension of `limitPeriod − K_u` across `0`) and the local plane transition between `period` and
every function meeting the §2.2 plane equation. S1 and S3 are not hypotheses: they come from `han`
through the chart transition (`suppliers_S1_S3_of_transition`). Conclusion: `AmendedTopBinders`.
Source: `G34PlaneCompletionActual.amended_completion_of_suppliers`,
`suppliers_S1_S3_of_transition`. -/
theorem amended_completion_of_S2_of_transition (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hS2 : ∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (htr : ∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        LocalPlaneTransition period limitPeriod (V ∩ (germ : Set Base))) :
    ∃ (limitPeriod : Base → Period)
      (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed mark
        period limitPeriod positiveMark principalPath germ chart ψ columns e :=
  G34PlaneCompletionActual.amended_completion_of_suppliers slitPin curvePin appendixPin winding
    hWinding hdual hperiod hframe_compat_scalarExtension seed mark hJ hpol period mapsTo
    filtration_eq positiveMark principalPath germ hgerm hCor47 han hscale hperiod_compat_marking
    fun L hL ↦
      ⟨(suppliers_S1_S3_of_transition period L _ han (htr L hL)).1, hS2 L hL,
        (suppliers_S1_S3_of_transition period L _ han (htr L hL)).2⟩

end Completion

end HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual

#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual.eventuallyEq_transitionMap
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual.analyticAt_of_transition
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual.ker_fderiv_eq_of_transition
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual.suppliers_S1_S3_of_transition
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionActual.amended_completion_of_S2_of_transition
