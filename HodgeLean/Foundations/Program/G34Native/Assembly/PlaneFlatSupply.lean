module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneChartTransitionFlat
public import HodgeLean.Foundations.Program.G34Native.Assembly.FlatPositiveMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodAnalytic
public import HodgeLean.Foundations.Program.G34Native.Assembly.HperiodBasePoint
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualWinding
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualCellsReadsSlitForm

/-! # The supplied retained marking is flat (items F2 and F4; exploratory)

`G34PlaneChartTransitionFlat.amended_completion_of_S2_of_flatRetainedMark` takes two premises on
Top's retained marking: `FlatRetainedMark … m₀` (F4) and `EigenHalf … m₀` (F2). This file
supplies both at the marking `jointRetainedMarkScaled hc` of `RetainedMarkNonchoice.lean`:

* `scaledReferenceMark p hc seed = p.marking⁻¹ ∘ (cellsSimilitude c)⁻¹ ∘ modelCoords seed`, the fixed
  reference marking (`referenceMarkOf` at scale `c`).
* `flatRetainedMark_gluedMarkScaled` (F4, generic): at a slit pin whose reference is `i`
  (`hz`), `gluedMarkScaled p hc seed off` is flat with `m₀ := scaledReferenceMark p hc seed`, for every
  germ and every `hscale`. The marking is only read at slit chart points `r · b'`, which always lie
  in `UnitPart` (`G34FlatPositiveMark.unitPart_chartPoint`), so `off` never enters. Inputs: the class
  of the straight segment from the reference to `b'` is the reversed projected class of any path
  from the principal lift of `b` to the constant reference (`segment_class_eq`; the route of
  `G34FlatPositiveMark.principalPath_class_eq_unitPath`, read at `b' = cover (principalLift b)`
  instead of `unitBase`), and the `unitPoint_eq` cast is removed by a generic cast lemma
  (`chartCoordsOn_indep`).
* `flatRetainedMark_actual`: F4 at Top's actual pins (`hz := HperiodBasePoint.actual_reference_eq`).
* `eigenHalf_of_intertwine` (F2, generic): a reference marking that carries the seed's quadratic
  action to `referenceOperator` sends the paper chart's eigenspace into the `-1` eigen coordinates
  (`+1` coordinates vanish). Inputs: `weil_period_marking_action`, `weil_chart_marking_eigenspaces`,
  `G34ActualJointMark.diagonal_operator_eq`, `G34FlatPositiveMark.leftEmbed_range`,
  `weil_chart_eigen_support`. `eigenHalf_scaledReferenceMark`: F2 for `scaledReferenceMark`
  (`G34ActualJointMark.marking_operator`, `modelCoords_J`).
* `amended_completion_actual_of_S2_of_cells`: at Top's actual pins, with every model-side binder
  taken from its supplier on this base, the hypotheses are `CellsReadsSlitForm jointAppendixCells c`
  (the scale premise behind `hpol`), any `principalPath`, S2 and `hCor47`; conclusion
  `AmendedTopBinders`.
* `amended_completion_actual_of_S2`: the same with the scale premise supplied
  (`G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm`): the hypotheses are S2 and the
  hypothesis `hCor47`. Assembly instrument: assumes the listed premises; it is not evidence that they
  hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply

open MarkedReferencePrymEndpoint (boundaryAnchor)
open G34RetainedMarkNonchoice G34ModelCoordinates G34ModelRetainedMark
open G34PlaneChartTransitionFlat (FlatRetainedMark EigenHalf psi principalTransport)
open G34TwoChartTop (eigenCoords)

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Idx" => (Fin 4 ⊕ Fin 4)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "nrm" => weil_period_normalization 3 1
local notation "Block" => (Fin 4 → ℂ)

/-! ### Generic lemmas -/

set_option maxHeartbeats 400000 in
/-- Transport along the reversed class is the inverse transport.
Source: `d1_LocalSystem.d1per_transport_trans`, `d1_LocalSystem.d1per_transport_refl`,
`Path.Homotopic.Quotient.symm_trans` (the proof of `LimitMixedHodgeTop3.transport_symm`). -/
theorem transport_symm {B : Type*} [TopologicalSpace B] (Ls : d1_LocalSystem B) {b b' : B}
    (g : Path.Homotopic.Quotient b b') : Ls.transport g.symm = (Ls.transport g).symm := by
  apply LinearEquiv.ext
  intro x
  apply (Ls.transport g).injective
  rw [← Ls.d1per_transport_trans g.symm g x, Path.Homotopic.Quotient.symm_trans]
  change Ls.transport (Path.Homotopic.Quotient.mk (Path.refl b')) x = _
  rw [Ls.d1per_transport_refl, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- The complexification of a rational linear equivalence preserves an intertwining relation.
Source: `TensorProduct.induction_on` (the proof of `b60c_complex_action_intertwines`). -/
theorem baseChangeEquiv_intertwine {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (e : M ≃ₗ[ℚ] N) (f : Module.End ℚ M) (g : Module.End ℚ N)
    (he : ∀ x, e (f x) = g (e x)) (x : ℂ ⊗[ℚ] M) :
    LinearEquiv.baseChange ℚ ℂ _ _ e (f.baseChange ℂ x) =
      g.baseChange ℂ (LinearEquiv.baseChange ℚ ℂ _ _ e x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, he]

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

/-! ### F4: the segment class at the principal lift -/

set_option maxHeartbeats 400000 in
/-- The principal lift of the straight segment from the reference to `b' = cover (principalLift b)`,
as a path from the constant reference to `principalLift b`, at a slit pin whose reference is `i`.
Source: Mathlib `Continuous.clog`; `G34RetainedMarkNonchoice.segment_mem` (positive real parts
along the segment), `G34FlatPositiveMark.principalLift_reference`, `boundary_cover_principalLift`
(the construction of `G34FlatPositiveMark.unitLiftPath`). -/
def segmentLift (hz : (D).reference = markedRootPlumbingReference) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift b)).val j).re) :
    Path (fun _ ↦ (D).reference) (boundary_principalLift b) where
  toFun s := boundary_principalLift
    (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb s)
  continuous_toFun := by
    refine continuous_pi fun j ↦ ?_
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    change Continuous fun s ↦ Function.Periodic.invQParam 1
      ((slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb s).val j)
    unfold Function.Periodic.invQParam
    refine continuous_const.mul (Continuous.clog ?_ fun s ↦ ?_)
    · exact (continuous_apply j).comp (continuous_subtype_val.comp
        (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb).continuous)
    · exact Or.inl ((segment_mem ref.2 (boundary_cover 17 (boundary_principalLift b)).2
        (D).reference_pos hb s).2 j)
  source' := by
    show boundary_principalLift
      (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb 0) = _
    rw [(slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb).source]
    exact G34FlatPositiveMark.principalLift_reference hz
  target' := by
    show boundary_principalLift
      (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb 1) = _
    rw [(slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb).target]
    exact congrArg boundary_principalLift (boundary_cover_principalLift b)

set_option maxHeartbeats 400000 in
/-- At a slit pin whose reference is `i`, the class of the straight segment from the reference to
`b' = cover (principalLift b)` is the reversed projected class of any path `γ` from the principal
lift of `b` to the constant reference.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Theorem `thm:transfer` (transport over a
simply connected domain; the citation of `G34FlatPositiveMark.principalPath_class_eq_unitPath`);
`boundary_cover_simplyConnected`, `segmentLift`, `boundary_cover_principalLift`. -/
theorem segment_class_eq (hz : (D).reference = markedRootPlumbingReference)
    (b : boundary_punctured 17)
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift b)).val j).re)
    (γ : Path (boundary_principalLift b) (fun _ ↦ (D).reference)) :
    Path.Homotopic.Quotient.mk
        (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb) =
      (Path.Homotopic.Quotient.mk (γ.map (boundary_cover 17).continuous)).symm := by
  let := boundary_cover_simplyConnected 17
  have h1 : (segmentLift hz b hb).map (boundary_cover 17).continuous =
      slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb := by
    apply Path.ext
    funext s
    exact boundary_cover_principalLift _
  rw [← Path.Homotopic.Quotient.mk_symm, Path.map_symm, ← h1]
  exact Quotient.sound
    ((SimplyConnectedSpace.paths_homotopic (segmentLift hz b hb) γ.symm).map (boundary_cover 17))

set_option maxHeartbeats 400000 in
/-- Transport along the segment from the reference to `b'` is the inverse of the principal-lift
transport `principalTransport b` of `G34PlaneChartTransitionFlat`.
Source: `segment_class_eq`, `transport_symm`. -/
theorem transport_segment_eq (hz : (D).reference = markedRootPlumbingReference)
    (b : boundary_punctured 17)
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift b)).val j).re) :
    (L).transport (Path.Homotopic.Quotient.mk
        (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb)) =
      (principalTransport slitPin b).symm := by
  unfold principalTransport
  rw [segment_class_eq hz b hb (PathConnectedSpace.somePath _ _), transport_symm]

/-! ### F4: the scale-`c` coordinates at a slit chart point -/

set_option maxHeartbeats 400000 in
/-- The fixed reference marking at scale `c`: `p.marking⁻¹ ∘ (cellsSimilitude c)⁻¹ ∘ modelCoords seed`
(`referenceMarkOf p seed` read through the similitude).
Source: `G34ModelRetainedMark.referenceMarkOf`, `G34RetainedMarkNonchoice.cellsSimilitudeEquiv`. -/
def scaledReferenceMark (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (seed : wtr_Domain 4) : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (L).fiber ref :=
  ((modelCoords seed).trans
    ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).trans p.marking.symm

/-- `scaledReferenceMark` applied.
Source: the definition of `scaledReferenceMark`. -/
theorem scaledReferenceMark_apply (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (y : HQ (retainedSeedFibre seed).X 1) :
    scaledReferenceMark p hc seed y =
      p.marking.symm ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).symm (modelCoords seed y)) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The scale-`c` coordinates of the selected fibre at the slit chart point of `x`: back along the
comparison at `x`, back along the segment from the reference to `x`, the marking of `p`, then
`cellsSimilitude c`.
Source: `G34RetainedMarkNonchoice.unitCoordsScaled` without the `unitPoint_eq` cast. -/
def chartCoords (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (x : boundary_punctured 17) (hx : ∀ j, 0 < (x.val j).re) :
    HQ (retainedPrymFibre (MarkedFullSlitMarking.chartPoint D x hx)).X 1 ≃ₗ[ℚ] (Idx → 𝕂) :=
  ((((D).compare x hx).symm.trans
    ((L).transport (Path.Homotopic.Quotient.mk (slitSegment ref x (D).reference_pos hx))).symm).trans
      p.marking).trans ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ)

set_option maxHeartbeats 400000 in
/-- `chartCoords` moved along an equation `chartPoint x hx = t` of retained points.
Source: `G34RetainedMarkNonchoice.fibreCast`. -/
def chartCoordsOn (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0) (t : Win)
    (x : boundary_punctured 17) (hx : ∀ j, 0 < (x.val j).re)
    (h : MarkedFullSlitMarking.chartPoint D x hx = t) :
    HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂) :=
  (fibreCast h).symm.trans (chartCoords p hc x hx)

set_option maxHeartbeats 400000 in
/-- `chartCoordsOn` does not depend on the point used to reach `t` (generic cast lemma).
Source: `G34FlatPositiveMark.chartPoint_injective`. -/
theorem chartCoordsOn_indep (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (t : Win) {x x' : boundary_punctured 17} (hx : ∀ j, 0 < (x.val j).re)
    (hx' : ∀ j, 0 < (x'.val j).re) (h : MarkedFullSlitMarking.chartPoint D x hx = t)
    (h' : MarkedFullSlitMarking.chartPoint D x' hx' = t) :
    chartCoordsOn p hc t x hx h = chartCoordsOn p hc t x' hx' h' := by
  obtain rfl : x = x' := G34FlatPositiveMark.chartPoint_injective hx hx' (h.trans h'.symm)
  rfl

set_option maxHeartbeats 400000 in
/-- The scale-`c` unit coordinates are `chartCoordsOn` at the rescaled point.
Source: the definitions of `unitCoordsScaled`, `unitCoords`, `unitPath`. -/
theorem unitCoordsScaled_eq_chartCoordsOn (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) {t : Win} (hu : UnitPart slitPin t) :
    unitCoordsScaled p hc hu =
      chartCoordsOn p hc t (unitBase hu) (unitBase_re_pos hu) (unitPoint_eq hu) :=
  LinearEquiv.ext fun _ ↦ rfl

set_option maxHeartbeats 400000 in
/-- At a slit chart point, the scale-`c` unit coordinates are `chartCoords`.
Source: `unitCoordsScaled_eq_chartCoordsOn`, `chartCoordsOn_indep`. -/
theorem unitCoordsScaled_chartPoint (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (x : boundary_punctured 17) (hx : ∀ j, 0 < (x.val j).re)
    (hU : UnitPart slitPin (MarkedFullSlitMarking.chartPoint D x hx)) :
    unitCoordsScaled p hc hU = chartCoords p hc x hx := by
  rw [unitCoordsScaled_eq_chartCoordsOn]
  exact (chartCoordsOn_indep p hc _ (unitBase_re_pos hU) hx (unitPoint_eq hU) rfl).trans
    (LinearEquiv.ext fun _ ↦ rfl)

/-! ### F4: the supplied marking is flat -/

/-- **`V ∩ germ ⊆ UnitPart` under `hscale`.** A retained point of `V ∩ germ` lies in `UnitPart`;
the only hypothesis is `hscale` (no germ shrinking: `UnitPart` is the conclusion of `hscale`).
Source: the definitions of `UnitPart` and `hscale` (`Assembly.Top`). -/
theorem unitPart_of_hscale (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    {t : Win} (ht : t.val ∈ V ∩ (germ : Set Base)) : UnitPart slitPin t :=
  hscale t.val ht

set_option maxHeartbeats 400000 in
/-- The slit chart point at which `FlatRetainedMark` reads the marking is the retained point `t`
itself: `r · cover (principalLift (t / r)) = t`.
Source: `boundary_cover_principalLift`, `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem chartPoint_principal_eq (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (t : Base) (ht : t ∈ V ∩ (germ : Set Base))
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift ⟨_, hscale t ht⟩)).val j).re) :
    MarkedFullSlitMarking.chartPoint D _ hb = ⟨t, ht.1⟩ := by
  apply Subtype.ext
  funext j
  have hr : ((D).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D).radius_pos.ne'
  change ((D).radius : ℂ) * (boundary_cover 17 (boundary_principalLift ⟨_, hscale t ht⟩)).val j = t j
  rw [boundary_cover_principalLift]
  change ((D).radius : ℂ) * (t j / ((D).radius : ℂ)) = t j
  field_simp

set_option maxHeartbeats 400000 in
/-- The point `t ∈ V ∩ germ` at which `FlatRetainedMark` reads the marking lies in `UnitPart`, so the
glued marking is `unitMarkScaled` there (never `off`).
Source: `chartPoint_principal_eq`, `unitPart_of_hscale`. -/
theorem unitPart_chartPoint_principal (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (t : Base) (ht : t ∈ V ∩ (germ : Set Base))
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift ⟨_, hscale t ht⟩)).val j).re) :
    UnitPart slitPin (MarkedFullSlitMarking.chartPoint D _ hb) := by
  rw [chartPoint_principal_eq germ hscale t ht hb]
  exact unitPart_of_hscale germ hscale ht

set_option maxHeartbeats 400000 in
/-- At the slit chart point `r · b'`, `b' = cover (principalLift b)`, the glued scale-`c` marking is
the reference marking `scaledReferenceMark` transported back along the principal-lift path and
compared: `gluedMarkScaled = compare_{b'} ∘ τ_b⁻¹ ∘ m₀`.
Source: `gluedMarkScaled_of_unit`, `G34FlatPositiveMark.unitPart_chartPoint`,
`unitCoordsScaled_chartPoint`, `transport_segment_eq`. -/
theorem gluedMarkScaled_chartPoint (hz : (D).reference = markedRootPlumbingReference)
    (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift b)).val j).re) :
    gluedMarkScaled p hc seed off ⟨_, (D).chart_mem _ hb⟩ =
      ((scaledReferenceMark p hc seed).trans (principalTransport slitPin b).symm).trans
        ((D).compare _ hb) := by
  have hU : UnitPart slitPin (MarkedFullSlitMarking.chartPoint D
      (boundary_cover 17 (boundary_principalLift b)) hb) :=
    G34FlatPositiveMark.unitPart_chartPoint _ hb
  change gluedMarkScaled p hc seed off (MarkedFullSlitMarking.chartPoint D _ hb) = _
  rw [gluedMarkScaled_of_unit p hc seed off hU]
  apply LinearEquiv.ext
  intro x
  rw [unitMarkScaled_eq]
  change (unitCoordsScaled p hc hU).symm (modelCoords seed x) = _
  rw [unitCoordsScaled_chartPoint p hc _ hb hU]
  change (D).compare _ hb ((L).transport (Path.Homotopic.Quotient.mk
      (slitSegment ref (boundary_cover 17 (boundary_principalLift b)) (D).reference_pos hb))
        (p.marking.symm (((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm
          (modelCoords seed x)))) =
    (D).compare _ hb ((principalTransport slitPin b).symm
      (p.marking.symm (((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm
        (modelCoords seed x))))
  rw [transport_segment_eq hz b hb]

set_option maxHeartbeats 400000 in
/-- **F4 (generic).** At a slit pin whose reference is `i`, the glued scale-`c` marking is flat on
`V ∩ germ` for every germ and every `hscale`, with reference marking `scaledReferenceMark p hc seed`.
The marking `off` (used off `UnitPart`) never enters: `FlatRetainedMark` reads the marking only at
slit chart points, which lie in `UnitPart`.
Source: `gluedMarkScaled_chartPoint`. -/
theorem flatRetainedMark_gluedMarkScaled (hz : (D).reference = markedRootPlumbingReference)
    (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17) :
    FlatRetainedMark slitPin seed (gluedMarkScaled p hc seed off) germ hscale
      (scaledReferenceMark p hc seed) :=
  fun t ht hb ↦ gluedMarkScaled_chartPoint hz p hc seed off ⟨_, hscale t ht⟩ hb

set_option maxHeartbeats 400000 in
/-- **F4 at Top's actual pins.** The supplied marking `jointRetainedMarkScaled hc` is flat on
`V ∩ germ` (any germ, any `hscale`) with `m₀ := scaledReferenceMark jointAppendixCells hc retainedSeed`.
Source: `flatRetainedMark_gluedMarkScaled`, `HperiodBasePoint.actual_reference_eq`. -/
theorem flatRetainedMark_actual {c : ℚ} (hc : c ≠ 0) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((MarkedPhiPoweredTransportSplit.rootData
      G34ActualPins.slitComparison.data).radius : ℂ)) ∈ boundary_punctured 17) :
    FlatRetainedMark G34ActualPins.slitComparison G34ActualPins.retainedSeed
      (jointRetainedMarkScaled hc) germ hscale
      (scaledReferenceMark G34ActualJointMark.jointAppendixCells hc G34ActualPins.retainedSeed) :=
  flatRetainedMark_gluedMarkScaled HperiodBasePoint.actual_reference_eq _ hc _ _ germ hscale

/-! ### F2: the eigenspace of the reference marking -/

set_option maxHeartbeats 400000 in
/-- **F2 (generic).** A reference marking `m₀` that carries the seed's quadratic action to the
transported Prym operator `referenceOperator` sends the paper chart `L ∘ chart⁻¹` into the `-1`
eigen coordinates of the model: the `+1` coordinates of `Ψ_m₀⁻¹ (L (chart⁻¹ v))` vanish (the first
case of `EigenHalf`).
Source: `weil_period_marking_action`, `weil_chart_marking_eigenspaces`,
`G34ActualJointMark.diagonal_operator_eq`, `G34FlatPositiveMark.leftEmbed_range`,
`weil_chart_eigen_support`. -/
theorem plusCoords_eq_zero_of_intertwine (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4) (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (L).fiber ref)
    (hm : ∀ x, m₀ ((retainedSeedFibre seed).W.J x) =
      G34ActualJointMark.referenceOperator slitPin (m₀ x)) (v : Block × Block) :
    (eigenCoords ((psi slitPin seed m₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))).2 = 0 := by
  have hroot : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  have hg : ∀ x, psi slitPin seed m₀ (weil_period_omegaC x) =
      -((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ) (psi slitPin seed m₀ x) := by
    intro x
    change LinearEquiv.baseChange ℚ ℂ _ _ m₀
        (weil_period_homologyEquiv 3 1 (by norm_num) seed (weil_period_omegaC x)) = _
    rw [weil_period_marking_action]
    exact (map_neg _ _).trans (congrArg Neg.neg (baseChangeEquiv_intertwine m₀ _ _ hm _))
  have hE := weil_chart_marking_eigenspaces weil_period_omegaC
    ((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ) (psi slitPin seed m₀) hg
    (Complex.I * (Real.sqrt 3 : ℂ))
  have hmem : appendixPin.leftEmbed ((marked_root_limit_chart true).symm v) ∈
      Module.End.eigenspace ((G34ActualJointMark.referenceOperator slitPin).baseChange ℂ)
        (Complex.I * (Real.sqrt 3 : ℂ)) := by
    have h0 : appendixPin.leftEmbed ((marked_root_limit_chart true).symm v) ∈
        Module.End.eigenspace (marked_diagonal_operator D) (hp_embed QuadraticAlgebra.omega) := by
      rw [← G34FlatPositiveMark.leftEmbed_range appendixPin]
      exact LinearMap.mem_range_self _ _
    rwa [G34ActualJointMark.diagonal_operator_eq, hroot] at h0
  rw [← hE] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  have hw' : (psi slitPin seed m₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)) = w := by
    rw [← hwv]
    exact (psi slitPin seed m₀).symm_apply_apply w
  rw [hw']
  have hω : weil_period_omegaC w =
      ((if (0 : Fin 2) = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • w := by
    rw [show ((if (0 : Fin 2) = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) =
      -(Complex.I * (Real.sqrt 3 : ℂ)) by simp]
    exact Module.End.mem_eigenspace_iff.1 hw
  have hz : ∀ q : Fin 4 ⊕ Fin 4, (weil_chart_eigenBasis nrm
      (weil_period_normalization_ne 3 1 (by norm_num))).repr w (1, q) = 0 :=
    fun q ↦ weil_chart_eigen_support nrm (weil_period_normalization_ne 3 1 (by norm_num)) 0 1
      (by decide) w hω q
  exact Prod.ext (funext fun i ↦ hz (Sum.inl i)) (funext fun i ↦ hz (Sum.inr i))

set_option maxHeartbeats 400000 in
/-- **F2 (generic), as `EigenHalf`:** the first (`-1`) case.
Source: `plusCoords_eq_zero_of_intertwine`. -/
theorem eigenHalf_of_intertwine (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4) (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (L).fiber ref)
    (hm : ∀ x, m₀ ((retainedSeedFibre seed).W.J x) =
      G34ActualJointMark.referenceOperator slitPin (m₀ x)) :
    EigenHalf slitPin curvePin appendixPin seed m₀ :=
  Or.inl (plusCoords_eq_zero_of_intertwine appendixPin seed m₀ hm)

set_option maxHeartbeats 400000 in
/-- `scaledReferenceMark` carries the seed's quadratic action to `referenceOperator`.
Source: `G34ActualJointMark.marking_operator`, `G34ModelCoordinates.modelCoords_J`, the
`K`-linearity of `cellsSimilitudeEquiv`. -/
theorem scaledReferenceMark_J (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (seed : wtr_Domain 4) (x : HQ (retainedSeedFibre seed).X 1) :
    scaledReferenceMark p hc seed ((retainedSeedFibre seed).W.J x) =
      G34ActualJointMark.referenceOperator slitPin (scaledReferenceMark p hc seed x) := by
  apply p.marking.injective
  rw [G34ActualJointMark.marking_operator]
  rw [scaledReferenceMark_apply, scaledReferenceMark_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  have hJ : modelCoords seed ((retainedSeedFibre seed).W.J x) =
      (QuadraticAlgebra.omega : 𝕂) • modelCoords seed x := modelCoords_J seed x
  rw [hJ]
  exact map_smul (cellsSimilitudeEquiv (ratCast_ne_zero' hc)).symm _ _

set_option maxHeartbeats 400000 in
/-- **F2 for the supplied reference marking.**
Source: `eigenHalf_of_intertwine`, `scaledReferenceMark_J`. -/
theorem eigenHalf_scaledReferenceMark (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) :
    EigenHalf slitPin curvePin p seed (scaledReferenceMark p hc seed) :=
  eigenHalf_of_intertwine p seed _ (scaledReferenceMark_J p hc seed)

set_option maxHeartbeats 400000 in
/-- **The sign at the actual objects.** At Top's actual pins, the paper chart read back through the
supplied reference marking lies in the `-1` eigen coordinates of the model (the `-i√3`
eigenspace of `weil_period_omegaC`): its `+1` coordinates vanish. So `EigenHalf` holds in its
first case, and `localPlaneTransition_of_flatReading` runs with `σ = id`, `g = Φ⁻¹ ∘ swap`.
Source: `plusCoords_eq_zero_of_intertwine`, `scaledReferenceMark_J`. -/
theorem plusCoords_eq_zero_actual {c : ℚ} (hc : c ≠ 0) (v : Block × Block) :
    (eigenCoords ((psi G34ActualPins.slitComparison G34ActualPins.retainedSeed
      (scaledReferenceMark G34ActualJointMark.jointAppendixCells hc G34ActualPins.retainedSeed)).symm
        (G34ActualJointMark.jointAppendixCells.leftEmbed
          ((marked_root_limit_chart true).symm v)))).2 = 0 :=
  plusCoords_eq_zero_of_intertwine _ _ _ (scaledReferenceMark_J _ hc _) v

/-! ### The completion at Top's actual pins -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) at Top's actual pins from S2, with the scale premise explicit.** At `slitComparison`, `curvePeriodMarks`,
`jointAppendixCells`, `g34Winding`, `retainedSeed`, `mark := jointRetainedMarkScaled hc`,
`period := jointPeriodScaled hc hcells`, `positiveMark := flatPositiveMark principalPath
jointAppendixCells` and the unit germ, every model-side binder of
`amended_completion_of_S2_of_flatRetainedMark` is its supplier on this base, and the flat-mark
premises are `flatRetainedMark_actual` (F4) and `eigenHalf_scaledReferenceMark` (F2). Remaining
hypotheses: `CellsReadsSlitForm jointAppendixCells c` (G34 v1.5 Proposition 7.1 at scale `c`; it
feeds `hpol` and `period`), any `principalPath`, S2, and `hCor47` (Top's binder 29,
`Top.lean:366-367`, at the unit germ; open, see `amended_completion_actual_of_S2`). Conclusion:
`AmendedTopBinders`.
Source: `G34PlaneChartTransitionFlat.amended_completion_of_S2_of_flatRetainedMark`,
`flatRetainedMark_actual`, `eigenHalf_scaledReferenceMark`, `G34PlaneWitnessActual.actual_hdual`,
`.actual_hperiod`, `.actual_frame_conclusion`, `G34ActualWinding.g34Winding_positive`,
`jointRetainedMarkScaled_quadratic`, `jointRetainedMarkScaled_polarization`,
`G34JointPeriodScaled.jointPeriodScaled_mapsTo`, `.jointPeriodScaled_filtration`,
`G34JointPeriodAnalytic.jointPeriodScaled_analytic`, `g34_hscale_unitGerm`,
`G34FlatPositiveMark.flat_hperiod_compat_marking`. -/
theorem amended_completion_actual_of_S2_of_cells {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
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
    ∃ (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e :=
  G34PlaneChartTransitionFlat.amended_completion_of_S2_of_flatRetainedMark _ _ _ _
    G34ActualWinding.g34Winding_positive
    (G34PlaneWitnessActual.actual_hdual _ rfl)
    (G34PlaneWitnessActual.actual_hperiod _ _ rfl HEq.rfl)
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
    _ _ (jointRetainedMarkScaled_quadratic hc) (jointRetainedMarkScaled_polarization hc hcells)
    _ (G34JointPeriodScaled.jointPeriodScaled_mapsTo hc hcells)
    (G34JointPeriodScaled.jointPeriodScaled_filtration hc hcells)
    _ principalPath g34UnitGerm g34UnitGerm_zero hCor47
    (G34JointPeriodAnalytic.jointPeriodScaled_analytic hc hcells) g34_hscale_unitGerm
    (G34FlatPositiveMark.flat_hperiod_compat_marking principalPath _) hS2
    _ (eigenHalf_scaledReferenceMark _ hc _) (flatRetainedMark_actual hc _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) at the actual data, from S2 and `hCor47`.** The scale premise
`CellsReadsSlitForm jointAppendixCells c` is supplied for some `c ≠ 0`
(`G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm`), so the hypotheses are S2 (and
the free choice of `principalPath`), with `hCor47` at the unit germ as the second hypothesis. The
marking and period map are those of that scale: `mark := jointRetainedMarkScaled hc`,
`period := jointPeriodScaled hc hcells`. Inputs: S2 and `hCor47`. Route of `hCor47`: `g34_top_hCor47_of_Prop46 h g34UnitGerm` from the Proposition
4.6 endpoint `g34_actual_Cor47_of_premises` (`Prop46.lean`), which has its own premises. Source:
`amended_completion_actual_of_S2_of_cells`,
`G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm`. -/
theorem amended_completion_actual_of_S2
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
        principalPath g34UnitGerm chart ψ columns e := by
  obtain ⟨c, hc, hcells⟩ := G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm
  exact ⟨c, hc, hcells, amended_completion_actual_of_S2_of_cells hc hcells principalPath hS2 hCor47⟩

end HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply

#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.transport_symm
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.segment_class_eq
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.transport_segment_eq
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.unitCoordsScaled_chartPoint
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.gluedMarkScaled_chartPoint
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.flatRetainedMark_gluedMarkScaled
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.flatRetainedMark_actual
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.unitPart_chartPoint_principal
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.plusCoords_eq_zero_of_intertwine
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.eigenHalf_of_intertwine
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.plusCoords_eq_zero_actual
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.scaledReferenceMark_J
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.eigenHalf_scaledReferenceMark
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneFlatSupply.amended_completion_actual_of_S2
