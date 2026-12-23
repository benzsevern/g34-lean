module

public import HodgeLean.Papers.G34.Assembly.JointPeriodLerayPlane
public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodAnalytic

@[expose] public section

/-!
# The joint period at the Leray cells is analytic on the unit germ (Leray chain D, unit R6, part 1)

- `analytic_of_filtration`: the body of `G34JointPeriodAnalytic.jointPeriodScaled_analytic`
  (`Foundations/Program/G34Native/Assembly/JointPeriodAnalytic.lean:281–452`), stated for any slit
  pin whose unit part contains the retained window's unit germ (`hU`), any appendix cell pin `p`,
  any scale `c`, any off-unit marking and any period map respecting the filtration for
  `gluedMarkScaled p hc retainedSeed off`. The pin-specific helpers of that file (`unitBaseOf`,
  `unitPart_of_mem`, the rescaling lemmas, `marking_baseChange_injective`,
  `flatPlane_holomorphic`, `periodMap_unitBaseOf`) are copied with the pin a variable; its generic
  lemmas (`holomorphicFamily_congr`, `holomorphicFamily_map`,
  `graphCoord_analyticOnNhd_of_holomorphicFamily`, `slitPatch_inter_unitGerm_isOpen`,
  `modelSide_injective`, `coord_eq_wtr_toMat`) are applied, not copied. The plane formula is
  `G34JointPeriodLerayPlane.plane_unit_of_filtration`.
- `unitPart_of_unitGerm_leray`: every retained point of the unit germ lies in the unit part of the
  Leray pin (the radius of its root datum is `markedRootPlumbingRadius = 1` by `rfl`; same body as
  unit R2's `g34_hscale_unitGerm_leray`, not on this base).
- `jointPeriodScaledLeray_analytic`: `AnalyticOnNhd ℂ (jointPeriodScaledLeray hq hcells)
  (SlitPatch ∩ g34UnitGerm)`, the binder `han` at the Leray cells. The seven old-cell mentions of
  the copied body (`G34ActualPins.slitComparison`, `G34ActualJointMark.jointAppendixCells`,
  `jointPeriodScaled`, `jointPeriodScaled_plane_unit`) are replaced by the pin and cells variables,
  and at the instance by the Leray pin, `jointAppendixCellsLeray` and `jointPeriodScaledLeray`.

The pins rest on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Scope: claimed, analyticity of the joint period at the Leray cells on `SlitPatch ∩ g34UnitGerm`.
Not claimed: any other conjunct of `AmendedTopBinders` at the Leray pins, the sheaf clause of
`lem:gm` (chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Set Filter Topology Manifold
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native
open scoped TensorProduct ContDiff Matrix

namespace HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic

open G34RetainedMarkNonchoice G34PositivePart G34ModelCoordinates
open G34JointPeriodAnalytic (holomorphicFamily_congr holomorphicFamily_map
  graphCoord_analyticOnNhd_of_holomorphicFamily slitPatch_inter_unitGerm_isOpen modelSide_injective
  coord_eq_wtr_toMat)
open G34JointPeriodLerayPlane (refPosOf unitBasePosOf plane_unit_of_filtration)
open MarkedReferencePrymEndpoint (boundaryAnchor)
open G34LerayPinCells (jointAppendixCellsLeray)
open G34LerayPin (slitComparisonPinLeray)
open G34JointPeriodLeray (jointPeriodScaledLeray jointPeriodScaledLeray_filtration)

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
local notation "DL" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data

/-! ### The slit pin as a variable -/

section Generic

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

variable (slitPin) in
open scoped Classical in
/-- The rescaled point `t / r` of a point of the base, as a point of the punctured polydisc where
it lies there (the reference otherwise).
Source: `G34RetainedMarkNonchoice.unitBase` (copy of `G34JointPeriodAnalytic.unitBaseOf`). -/
def unitBaseOfPin (t : Base) : boundary_punctured 17 :=
  if h : (fun j ↦ t j / ((D).radius : ℂ)) ∈ boundary_punctured 17 then ⟨_, h⟩ else ref

/-- On the unit part, `unitBaseOfPin` is the rescaled point `unitBase`.
Source: `unitBaseOfPin` (`dite_eq_left`). -/
theorem unitBaseOfPin_eq {t : Win} (hu : UnitPart slitPin t) :
    unitBaseOfPin slitPin t.val = unitBase hu :=
  dite_eq_left hu

set_option maxHeartbeats 400000 in
/-- The rescaling `unitBaseOfPin` is holomorphic on `SlitPatch ∩ g34UnitGerm` when the unit part
contains the unit germ.
Source: `ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff`; the map `t ↦ t / r` is linear (copy of
`G34JointPeriodAnalytic.unitBaseOf_contMDiffOn`). -/
theorem unitBaseOfPin_contMDiffOn
    (hU : ∀ t : Win, t.val ∈ (g34UnitGerm : Set Base) → UnitPart slitPin t) :
    ContMDiffOn 𝓘(ℂ, Base) 𝓘(ℂ, Base) ω (unitBaseOfPin slitPin)
      (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  have hlin : ContDiff ℂ ω (fun s : Base ↦ fun j ↦ s j / ((D).radius : ℂ)) := by
    exact contDiff_pi.2 fun j ↦ (contDiff_apply ℂ (fun _ : Fin 17 ↦ ℂ) j).div_const _
  have heq : (Subtype.val ∘ unitBaseOfPin slitPin) =ᶠ[𝓝 t]
      (fun s : Base ↦ fun j ↦ s j / ((D).radius : ℂ)) :=
    Filter.eventuallyEq_of_mem (slitPatch_inter_unitGerm_isOpen.mem_nhds ht) fun s hs ↦ by
      exact congrArg Subtype.val (unitBaseOfPin_eq (t := ⟨s, hs.1⟩) (hU ⟨s, hs.1⟩ hs.2))
  have h : ContMDiffAt 𝓘(ℂ, Base) 𝓘(ℂ, Base) ω (Subtype.val ∘ unitBaseOfPin slitPin) t :=
    hlin.contMDiff.contMDiffAt.congr_of_eventuallyEq heq
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := boundary_punctured 17) (unitBaseOfPin slitPin) _ _).mp h

/-- The rescaling maps `SlitPatch ∩ g34UnitGerm` into the positive region when the unit part
contains the unit germ.
Source: `G34PositivePart.unitBase_mem_posPart` (copy of `G34JointPeriodAnalytic.unitBaseOf_mapsTo`). -/
theorem unitBaseOfPin_mapsTo
    (hU : ∀ t : Win, t.val ∈ (g34UnitGerm : Set Base) → UnitPart slitPin t) :
    MapsTo (unitBaseOfPin slitPin) (SlitPatch ∩ (g34UnitGerm : Set Base)) posPart := by
  intro t ht
  have h := unitBaseOfPin_eq (t := ⟨t, ht.1⟩) (hU ⟨t, ht.1⟩ ht.2)
  show unitBaseOfPin slitPin t ∈ posPart
  rw [show unitBaseOfPin slitPin t = unitBase (hU ⟨t, ht.1⟩ ht.2) from h]
  exact unitBase_mem_posPart (hU ⟨t, ht.1⟩ ht.2)

/-- The marking of an appendix cell pin, base-changed to `ℂ`, is injective.
Source: `LinearEquiv.baseChange` (copy of `G34JointPeriodAnalytic.marking_baseChange_injective`). -/
theorem marking_baseChange_injective_of (p : G34PhiAppendixCellPin slitPin curvePin) :
    Function.Injective (p.marking.toLinearMap.baseChange ℂ) := by
  have he : p.marking.toLinearMap.baseChange ℂ = (p.marking.baseChange ℚ ℂ _ _).toLinearMap := rfl
  rw [he]
  exact (p.marking.baseChange ℚ ℂ _ _).injective

set_option maxHeartbeats 400000 in
/-- The flat plane `t ↦ (p.marking ⊗ ℂ) (d1_periodMap D.variation posPart _ ref (t / r) 1)` is a
holomorphic family of subspaces on `SlitPatch ∩ g34UnitGerm` when the unit part contains the unit
germ. Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1 (`d1_periodMap_holomorphic`; citation not checked against the text);
`boundary_holomorphicFamily_comp` (copy of `G34JointPeriodAnalytic.flatPlane_holomorphic`). -/
theorem flatPlane_holomorphic_of (p : G34PhiAppendixCellPin slitPin curvePin)
    (hU : ∀ t : Win, t.val ∈ (g34UnitGerm : Set Base) → UnitPart slitPin t) :
    d1_IsHolomorphicFamilyOn Base
      (fun t : Base ↦ (d1_periodMap (D).variation posPart posPart_isSimplyConnected
        (refPosOf slitPin) (unitBaseOfPin slitPin t) 1).map (p.marking.toLinearMap.baseChange ℂ))
      (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  have h1 := d1_periodMap_holomorphic (D).variation posPart posPart_isSimplyConnected
    posPart_isOpen (refPosOf slitPin) 1
  have h2 := boundary_holomorphicFamily_comp _ _ h1 (unitBaseOfPin slitPin) _
    slitPatch_inter_unitGerm_isOpen (unitBaseOfPin_contMDiffOn hU) (unitBaseOfPin_mapsTo hU)
  exact holomorphicFamily_map h2 _ (marking_baseChange_injective_of p)

set_option maxHeartbeats 400000 in
/-- On the unit part, `d1_periodMap` at the rescaled point is the flat transport of `F¹` from it.
Source: `d1_periodMap` (branch `b ∈ posPart`), `unitBaseOfPin_eq` (copy of
`G34JointPeriodAnalytic.periodMap_unitBaseOf`). -/
theorem periodMap_unitBaseOfPin {t : Win} (hu : UnitPart slitPin t) :
    d1_periodMap (D).variation posPart posPart_isSimplyConnected (refPosOf slitPin)
        (unitBaseOfPin slitPin t.val) 1 =
      ((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
          (refPosOf slitPin)).toLinearMap := by
  rw [unitBaseOfPin_eq hu]
  exact dite_eq_left (unitBase_mem_posPart hu)

set_option maxHeartbeats 400000 in
/-- **Analyticity for any period respecting the filtration of a scale-`c` glued marking**, on
`SlitPatch ∩ g34UnitGerm`, when the unit part of the slit pin contains the unit germ.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Theorem `thm:transfer`, TeX l.369 (as cited
at `jointPeriodScaled_analytic`); body of `G34JointPeriodAnalytic.jointPeriodScaled_analytic` with
the pin, cells, off-unit marking and period variables. -/
theorem analytic_of_filtration (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (off : G34RetainedPeriodPin.Marking G34ActualPins.retainedSeed)
    {P : Base → Period}
    (hF : G34RetainedPeriodPin.RespectsFiltration
      (gluedMarkScaled p hc G34ActualPins.retainedSeed off) P)
    (hU : ∀ t : Win, t.val ∈ (g34UnitGerm : Set Base) → UnitPart slitPin t) :
    AnalyticOnNhd ℂ P (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  have hhol : d1_IsHolomorphicFamilyOn Base
      (fun t ↦ (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (P t))).map
          (((modelCoords G34ActualPins.retainedSeed).trans
            ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).toLinearMap.baseChange
              ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap))
      (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
    refine holomorphicFamily_congr (flatPlane_holomorphic_of p hU) fun t ht ↦ ?_
    have hu := hU ⟨t, ht.1⟩ ht.2
    have hplane := plane_unit_of_filtration p hc G34ActualPins.retainedSeed off hF hu
    have hpm := periodMap_unitBaseOfPin hu
    exact (congrArg (fun X ↦ X.map (p.marking.toLinearMap.baseChange ℂ)) hpm).trans hplane.symm
  have hZ := graphCoord_analyticOnNhd_of_holomorphicFamily (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by norm_num)) _ (modelSide_injective hc)
    (fun t ↦ wtr_toMat 4 (P t)) _ hhol
  intro t ht
  refine AnalyticAt.pi (f := fun k s ↦ P s k) fun k ↦ ?_
  have hk := hZ (finProdFinEquiv.symm (Fin.cast (sq 4) k)).1
    (finProdFinEquiv.symm (Fin.cast (sq 4) k)).2 t ht
  refine hk.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (coord_eq_wtr_toMat (P s) k).symm

end Generic

/-! ### The instance at the Leray cells -/

set_option maxHeartbeats 400000 in
/-- At the Leray pin, every retained point in the unit germ lies in the unit part: the radius of
the root datum is `markedRootPlumbingRadius = 1`. The pin rests on F′2's definitional variation
clause, which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A (the root plumbing
radius, as cited at `g34_hscale_unitGerm`); same body as unit R2's `g34_hscale_unitGerm_leray`. -/
theorem unitPart_of_unitGerm_leray (t : Win) (ht : t.val ∈ (g34UnitGerm : Set Base)) :
    UnitPart slitComparisonPinLeray t := by
  have hr : (DL).radius = markedRootPlumbingRadius := rfl
  show (fun j ↦ t.val j / ((DL).radius : ℂ)) ∈ boundary_punctured 17
  rw [hr]
  have hball : ‖t.val‖ < 1 := mem_ball_zero_iff.mp ht
  intro j
  have hre : 0 < (t.val j).re := t.2.2 j
  have hnorm : ‖t.val j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm t.val j) hball
  have hne : t.val j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  change 0 < ‖t.val j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ ∧
    ‖t.val j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ < 1
  rw [show markedRootPlumbingRadius = 1 from rfl, Complex.ofReal_one, div_one]
  exact ⟨norm_pos_iff.mpr hne, hnorm⟩

set_option maxHeartbeats 400000 in
/-- **The joint period at the Leray cells is analytic on `SlitPatch ∩ g34UnitGerm`**: the binder
`han` of `g34_actual_theoremA_of_premises` at `period := jointPeriodScaledLeray hq hcells` and
`germ := g34UnitGerm`. The pin rests on F′2's definitional variation clause, which stands in for
`lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2, and §6, proof of
Theorem `thm:transfer`, l.369 (the period map is holomorphic, built from one marking transported
over a simply connected polydisc); `analytic_of_filtration` at `jointPeriodScaledLeray_filtration`
and `unitPart_of_unitGerm_leray`. -/
theorem jointPeriodScaledLeray_analytic {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) :
    AnalyticOnNhd ℂ (jointPeriodScaledLeray hq hcells) (SlitPatch ∩ (g34UnitGerm : Set Base)) :=
  analytic_of_filtration jointAppendixCellsLeray hq G34ActualPins.retainedMarking
    (jointPeriodScaledLeray_filtration hq hcells) unitPart_of_unitGerm_leray

end HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic

#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.unitBaseOfPin
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.unitBaseOfPin_eq
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.unitBaseOfPin_contMDiffOn
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.unitBaseOfPin_mapsTo
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.marking_baseChange_injective_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.flatPlane_holomorphic_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.periodMap_unitBaseOfPin
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.analytic_of_filtration
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.unitPart_of_unitGerm_leray
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayAnalytic.jointPeriodScaledLeray_analytic
