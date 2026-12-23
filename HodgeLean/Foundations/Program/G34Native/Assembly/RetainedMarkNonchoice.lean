module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ModelCellsRetainedMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.GermScale

/-! # A retained marking read from the slit comparison, without a bare choice

`G34ActualPins.retainedMarking` is `Exists.choose` of `marked_slit_common_rational_marking`
(Landherr, pointwise in `t`). This file builds the retained marking from the slit datum instead:

`unitMark p seed t hu = compare(b) ∘ transport(ref → b) ∘ referenceMarkOf p seed`,

where `b = t / r` is the rescaled retained point (`r = D.radius`), `transport` is the transport
of `D.variation.L` along the straight segment from the reference `ref = boundaryAnchor D` to `b`
(`slitSegment`; the positive part of the punctured unit polydisc is convex), `compare(b)` is the
fibrewise comparison of the slit datum, and `referenceMarkOf p seed = p.marking⁻¹ ∘ modelCoords seed`
marks the reference fibre through the model coordinates.

* `unitMark` is defined at every retained point `t` whose rescaling `t / r` lies in the punctured
  unit polydisc (`UnitPart`): there `D.compare` exists. This is the hypothesis `hscale` of
  `g34_actual_theoremA_of_premises`, so it covers `SlitPatch ∩ germ` whenever `hscale` holds; at the
  actual pin with the unit germ this is `unitPart_of_unitGerm` (from `g34_hscale_unitGerm`).
* Quadratic law (`unitCoords_J`, `unitMark_quadratic`): from the flat rational action of the slit
  pin (`G34SlitComparisonPin.flat_quadratic_action`), which is the same operator as
  `referenceOperator` at the reference (`flatAction_ref`), and `G34ActualJointMark.marking_operator`.
* Polarization law (`unitCoords_form`, `unitMark_polarization`): from `D.compare_polarization`, the
  flatness of `D.variation.Q`, and the named premise `CellsReadsSlitForm p 1`: `p.marking` reads
  `D.variation.Q` at the reference as the `ϑ`-coefficient of the cells' form `ūᵀ (ϑ S) v`.
  G34 v1.5, Proposition 7.1, gives only `c h` (or `c h̄`) for a nonzero rational `c`; scale `1` is a
  normalization without proof, so `CellsReadsSlitForm p 1` is a hypothesis, not a supplied fact.
* Scale-`c` form (`unitMarkScaled_polarization`, `jointRetainedMarkScaled_polarization`): under
  `CellsReadsSlitForm p c` for any nonzero rational `c` (Proposition 7.1, unconjugated branch), the
  unit coordinates followed by the explicit similitude `cellsSimilitude c` (multiplier `c`, built
  from the shear of `G34ModelCoordinates`) satisfy the law with no normalization assumption. The
  scale is unique (`G34RetainedMarkNonchoiceChecks.cellsReadsSlitForm_scale_unique`), so if the
  actual `c` is not `1`, `CellsReadsSlitForm p 1` is false there. The actual `c` at
  `jointAppendixCells` is not computable on this base: the pin's `endpointComparison` carries only
  the quadratic law, and no declaration relates the Prym polarization to the cells' coordinates.
* `gluedMark p seed off` is a full `G34RetainedPeriodPin.Marking seed`: `unitMark` on `UnitPart`,
  the explicit argument `off` elsewhere. Its laws hold given those of `off`
  (`gluedMark_quadratic`, `gluedMark_polarization`).
* The retained window is not inside `UnitPart` at the actual pin: the all-ones reference
  `retainedSmoothingReference` is outside it
  (`G34RetainedMarkNonchoiceChecks.reference_not_unitPart`): the actual radius is `1` and the
  window reaches `‖t_j‖ ≥ 1`. Off `UnitPart` no comparison is on this base, so
  `jointRetainedMark` uses `off := G34ActualPins.retainedMarking` there (still the bare choice).

Choices that remain inside the construction: the slit datum `D` (`MarkedActualDiagonal.actualD`, an
`Exists.choose` in `MarkedFullBasePrymTransport.integralData`) and the model marking
`G34ModelCoordinates.modelMarking` (Landherr). Both enter only through named lemmas: the fields
`compare_polarization`, `variation.flat` and the pin law `flat_quadratic_action` of `D`, and
`modelCoords_J`, `modelCoords_form`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.Symplectic
open scoped Matrix

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedMarkNonchoice

open G34ModelCoordinates G34ModelRetainedMark
open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Idx" => (Fin 4 ⊕ Fin 4)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L

/-! ### Equal retained points -/

set_option maxHeartbeats 400000 in
/-- The identification of the selected Prym cohomology at two equal retained points.
Source: `Eq.rec`. -/
def fibreCast {t t' : Win} (h : t = t') :
    HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] HQ (retainedPrymFibre t').X 1 :=
  h ▸ LinearEquiv.refl ℚ _

set_option maxHeartbeats 400000 in
/-- `fibreCast⁻¹` intertwines the quadratic actions.
Source: `fibreCast`. -/
theorem fibreCast_symm_J {t t' : Win} (h : t = t') (y : HQ (retainedPrymFibre t').X 1) :
    (fibreCast h).symm ((retainedPrymFibre t').W.J y) =
      (retainedPrymFibre t).W.J ((fibreCast h).symm y) := by
  subst h
  rfl

set_option maxHeartbeats 400000 in
/-- `fibreCast⁻¹` preserves the polarization forms.
Source: `fibreCast`. -/
theorem fibreCast_symm_form {t t' : Win} (h : t = t')
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (retainedPrymFibre t).pol))
    (hnd' : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t').X)
      (retainedPrymFibre t').pol))
    (y y' : HQ (retainedPrymFibre t').X 1) :
    polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X) hnd
        ((fibreCast h).symm y) ((fibreCast h).symm y') =
      polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t').X) hnd' y y' := by
  subst h
  rfl

/-! ### The straight segment in the positive punctured polydisc -/

set_option maxHeartbeats 400000 in
/-- A convex combination of two points of the punctured unit polydisc with positive real parts
stays there and keeps positive real parts.
Source: the triangle inequality and linearity of `Complex.re`. -/
theorem segment_mem {a c : Fin 17 → ℂ} (ha : a ∈ boundary_punctured 17)
    (hc : c ∈ boundary_punctured 17) (ha' : ∀ j, 0 < (a j).re) (hc' : ∀ j, 0 < (c j).re)
    (s : unitInterval) :
    (fun j ↦ a j + ((s : ℝ) : ℂ) * (c j - a j)) ∈ boundary_punctured 17 ∧
      ∀ j, 0 < (a j + ((s : ℝ) : ℂ) * (c j - a j)).re := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hre : ∀ j, 0 < (a j + ((s : ℝ) : ℂ) * (c j - a j)).re := by
    intro j
    have e : (a j + ((s : ℝ) : ℂ) * (c j - a j)).re =
        (1 - (s : ℝ)) * (a j).re + (s : ℝ) * (c j).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
      ring
    rw [e]
    rcases lt_or_eq_of_le hs1 with h | h
    · have := mul_pos (sub_pos.mpr h) (ha' j)
      have := mul_nonneg hs0 (hc' j).le
      linarith
    · rw [h, sub_self, zero_mul, zero_add, one_mul]
      exact hc' j
  refine ⟨fun j ↦ ⟨?_, ?_⟩, hre⟩
  · apply norm_pos_iff.mpr
    intro h0
    have := hre j
    simp only at h0
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this
  · have ha1 : ‖a j‖ < 1 := (ha j).2
    have hc1 : ‖c j‖ < 1 := (hc j).2
    have e : a j + ((s : ℝ) : ℂ) * (c j - a j) =
        ((1 - (s : ℝ) : ℝ) : ℂ) * a j + ((s : ℝ) : ℂ) * c j := by
      push_cast
      ring
    show ‖a j + ((s : ℝ) : ℂ) * (c j - a j)‖ < 1
    rw [e]
    calc ‖((1 - (s : ℝ) : ℝ) : ℂ) * a j + ((s : ℝ) : ℂ) * c j‖
        ≤ ‖((1 - (s : ℝ) : ℝ) : ℂ) * a j‖ + ‖((s : ℝ) : ℂ) * c j‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖a j‖ + (s : ℝ) * ‖c j‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hs1),
          Complex.norm_of_nonneg hs0]
      _ < 1 := by
        rcases lt_or_eq_of_le hs1 with h | h
        · have := mul_lt_mul_of_pos_left ha1 (sub_pos.mpr h)
          have := mul_le_mul_of_nonneg_left hc1.le hs0
          linarith
        · rw [h, sub_self, zero_mul, zero_add, one_mul]
          exact hc1

set_option maxHeartbeats 400000 in
/-- The straight segment `s ↦ a + s (c - a)` between two points of the punctured unit polydisc
with positive real parts.
Source: `segment_mem`. -/
def slitSegment (a c : boundary_punctured 17) (ha : ∀ j, 0 < (a.val j).re)
    (hc : ∀ j, 0 < (c.val j).re) : Path a c where
  toFun s := ⟨fun j ↦ a.val j + ((s : ℝ) : ℂ) * (c.val j - a.val j),
    (segment_mem a.2 c.2 ha hc s).1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  source' := by
    apply Subtype.ext
    funext j
    simp
  target' := by
    apply Subtype.ext
    funext j
    simp

/-! ### The unit part of the retained window -/

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

variable (slitPin) in
/-- The retained points whose rescaling `t / r` by the slit radius lies in the punctured unit
polydisc, where the slit comparison `D.compare` exists. It is the condition `hscale` of
`g34_actual_theoremA_of_premises`.
Source: `MarkedDiagonalIntegralDataOf.compare`; `Assembly.Top` (`hscale`). -/
def UnitPart (t : Win) : Prop :=
  (fun j ↦ t.val j / ((D).radius : ℂ)) ∈ boundary_punctured 17

/-- The rescaled point `t / r` of a retained point in the unit part.
Source: `UnitPart`. -/
def unitBase {t : Win} (hu : UnitPart slitPin t) : boundary_punctured 17 := ⟨_, hu⟩

set_option maxHeartbeats 400000 in
/-- The rescaled point has positive real parts.
Source: `marked_smoothing_domain` (the positive slit) and `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem unitBase_re_pos {t : Win} (hu : UnitPart slitPin t) :
    ∀ j, 0 < ((unitBase hu).val j).re := by
  intro j
  change 0 < (t.val j / ((D).radius : ℂ)).re
  rw [Complex.div_ofReal_re]
  exact div_pos (t.2.2 j) (D).radius_pos

set_option maxHeartbeats 400000 in
/-- The slit chart point of the rescaled point is the retained point.
Source: `MarkedDiagonalIntegralDataOf.radius_pos`. -/
theorem unitPoint_eq {t : Win} (hu : UnitPart slitPin t) :
    (⟨fun j ↦ ((D).radius : ℂ) * (unitBase hu).val j,
      (D).chart_mem (unitBase hu) (unitBase_re_pos hu)⟩ : Win) = t := by
  apply Subtype.ext
  funext j
  have hr : ((D).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D).radius_pos.ne'
  change ((D).radius : ℂ) * (t.val j / ((D).radius : ℂ)) = t.val j
  field_simp

/-- The segment from the reference to the rescaled point.
Source: `slitSegment`. -/
def unitPath {t : Win} (hu : UnitPart slitPin t) : Path ref (unitBase hu) :=
  slitSegment ref (unitBase hu) (D).reference_pos (unitBase_re_pos hu)

/-! ### The coordinates and the marking -/

set_option maxHeartbeats 400000 in
/-- `K⁸` coordinates of the selected Prym fibre at a retained point of the unit part: back along
the slit comparison at `t / r`, back along the segment transport to the reference, then the
marking of the appendix pin `p`.
Source: `MarkedDiagonalIntegralDataOf.compare`, `d1_LocalSystem.transport`,
`G34PhiAppendixCellPin.marking`. -/
def unitCoords (p : G34PhiAppendixCellPin slitPin curvePin) {t : Win} (hu : UnitPart slitPin t) :
    HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂) :=
  (((fibreCast (unitPoint_eq hu)).symm.trans
    ((D).compare (unitBase hu) (unitBase_re_pos hu)).symm).trans
      ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm).trans p.marking

set_option maxHeartbeats 400000 in
/-- The retained marking on the unit part: `compare(t / r) ∘ transport(ref → t / r) ∘ e`, with
`e = referenceMarkOf p seed = p.marking⁻¹ ∘ modelCoords seed`.
Source: `G34ModelRetainedMark.markOf`, `unitCoords`. -/
def unitMark (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4) {t : Win}
    (hu : UnitPart slitPin t) :
    HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] HQ (retainedPrymFibre t).X 1 :=
  markOf seed (unitCoords p hu)

set_option maxHeartbeats 400000 in
/-- `unitMark` is the composite `compare ∘ transport ∘ referenceMarkOf`.
Source: the definitions of `unitMark`, `unitCoords`, `referenceMarkOf`. -/
theorem unitMark_apply (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    {t : Win} (hu : UnitPart slitPin t) (x : HQ (retainedSeedFibre seed).X 1) :
    unitMark p seed hu x =
      fibreCast (unitPoint_eq hu) ((D).compare (unitBase hu) (unitBase_re_pos hu)
        ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu)) (referenceMarkOf p seed x))) :=
  rfl

/-! ### The quadratic law -/

set_option maxHeartbeats 400000 in
/-- At the reference, a flat rational action carried by the comparison to the quadratic action is
`referenceOperator`.
Source: `G34ActualJointMark.referenceOperator`. -/
theorem flatAction_ref
    (A : ∀ b, Module.End ℚ ((L).fiber b))
    (hcmp : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      (D).compare b hb (A b x) =
        ((Prym).fiber (markedRootPlumbingSelector markedRootPlumbingExponent
          ⟨_, (D).chart_mem b hb⟩)).W.J ((D).compare b hb x))
    (v : (L).fiber ref) :
    A ref v = G34ActualJointMark.referenceOperator slitPin v := by
  apply ((D).compare ref (D).reference_pos).injective
  rw [hcmp]
  exact (((D).compare ref (D).reference_pos).apply_symm_apply _).symm

set_option maxHeartbeats 400000 in
/-- The unit coordinates carry the quadratic action of the selected fibre to multiplication by
`ϑ = √-3`.
Source: `G34SlitComparisonPin.flat_quadratic_action`, `flatAction_ref`,
`G34ActualJointMark.marking_operator`. -/
theorem unitCoords_J (p : G34PhiAppendixCellPin slitPin curvePin) {t : Win}
    (hu : UnitPart slitPin t) (y : HQ (retainedPrymFibre t).X 1) :
    unitCoords p hu ((retainedPrymFibre t).W.J y) =
      (QuadraticAlgebra.omega : 𝕂) • unitCoords p hu y := by
  obtain ⟨A, hflat, hcmp⟩ := slitPin.flat_quadratic_action
  have hc : ∀ z, ((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
      (((Prym).fiber (markedRootPlumbingSelector markedRootPlumbingExponent
        ⟨_, (D).chart_mem (unitBase hu) (unitBase_re_pos hu)⟩)).W.J z) =
      A (unitBase hu) (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm z) := by
    intro z
    apply ((D).compare (unitBase hu) (unitBase_re_pos hu)).injective
    rw [hcmp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have ht : ∀ w, ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
      (A (unitBase hu) w) =
      A ref (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm w) := by
    intro w
    apply ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).injective
    rw [hflat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change p.marking (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
      (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
        ((fibreCast (unitPoint_eq hu)).symm ((retainedPrymFibre t).W.J y)))) =
    (QuadraticAlgebra.omega : 𝕂) • p.marking
      (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
        (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
          ((fibreCast (unitPoint_eq hu)).symm y)))
  rw [fibreCast_symm_J]
  erw [hc]
  rw [ht, flatAction_ref A hcmp]
  exact G34ActualJointMark.marking_operator p _

set_option maxHeartbeats 400000 in
/-- The quadratic law of the unit marking.
Source: `G34ModelRetainedMark.markOf_quadratic`, `unitCoords_J`. -/
theorem unitMark_quadratic (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    {t : Win} (hu : UnitPart slitPin t) (x : HQ (retainedSeedFibre seed).X 1) :
    unitMark p seed hu ((retainedSeedFibre seed).W.J x) =
      (retainedPrymFibre t).W.J (unitMark p seed hu x) :=
  markOf_quadratic seed (unitCoords p hu) (unitCoords_J p hu) x

/-! ### The polarization law -/

/-- The premise that the marking of the appendix pin `p` reads the slit polarization
`D.variation.Q` at the reference as `c` times the `ϑ`-coefficient of the cells' form
`ūᵀ (ϑ S) v`, for a rational scale `c`. Open Prym-side Appendix A content, not a supplier.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §7, Proposition 7.1 (checked against source): under a
`K`-linear or `K`-antilinear isomorphism `H₁(A_σ(C), ℚ) ≅ V_par` the Hermitian form is a nonzero
rational multiple `c h` of `h`, or of `h̄`; Lemma 7.2 (`h = ϑ𝒮`). This Prop is the `K`-linear
branch at scale `c`. Scale `1` (`CellsReadsSlitForm p 1`) is a normalization without proof: nothing in
the paper or on this base fixes `c = 1`, and the pin's `endpointComparison` carries no
polarization law. -/
def CellsReadsSlitForm (p : G34PhiAppendixCellPin slitPin curvePin) (c : ℚ) : Prop :=
  ∀ v v' : (L).fiber ref,
    (D).variation.Q ref v v' = ((c : 𝕂) * cellsForm (p.marking v) (p.marking v')).im

set_option maxHeartbeats 400000 in
/-- The unit coordinates carry the polarization form of the selected fibre to `c` times the
`ϑ`-coefficient of the cells' form, given `CellsReadsSlitForm p c`.
Source: `MarkedDiagonalIntegralDataOf.compare_polarization`, `d1_PolarizedVHS.flat`,
`CellsReadsSlitForm`. -/
theorem unitCoords_form_mul (p : G34PhiAppendixCellPin slitPin curvePin) {t : Win}
    (hu : UnitPart slitPin t) (c : ℚ) (hcells : CellsReadsSlitForm p c)
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (retainedPrymFibre t).pol))
    (y y' : HQ (retainedPrymFibre t).X 1) :
    polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X) hnd y y' =
      ((c : 𝕂) * cellsForm (unitCoords p hu y) (unitCoords p hu y')).im := by
  change _ = ((c : 𝕂) * cellsForm (p.marking
      (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
      (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
        ((fibreCast (unitPoint_eq hu)).symm y))))
    (p.marking (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
      (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
        ((fibreCast (unitPoint_eq hu)).symm y'))))).im
  rw [← hcells, ← (D).variation.flat _ _ (Path.Homotopic.Quotient.mk (unitPath hu)),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hpol := (D).compare_polarization (unitBase hu) (unitBase_re_pos hu)
    (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm ((fibreCast (unitPoint_eq hu)).symm y))
    (((D).compare (unitBase hu) (unitBase_re_pos hu)).symm ((fibreCast (unitPoint_eq hu)).symm y'))
  rw [hpol]
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (fibreCast_symm_form (unitPoint_eq hu) _ hnd y y').symm

set_option maxHeartbeats 400000 in
/-- The unit coordinates carry the polarization form of the selected fibre to the
`ϑ`-coefficient of the cells' form, given the scale-`1` premise `CellsReadsSlitForm p 1`.
Source: `unitCoords_form_mul` at `c = 1`. -/
theorem unitCoords_form (p : G34PhiAppendixCellPin slitPin curvePin) {t : Win}
    (hu : UnitPart slitPin t) (hcells : CellsReadsSlitForm p 1)
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (retainedPrymFibre t).pol))
    (y y' : HQ (retainedPrymFibre t).X 1) :
    polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X) hnd y y' =
      (cellsForm (unitCoords p hu y) (unitCoords p hu y')).im := by
  rw [unitCoords_form_mul p hu 1 hcells hnd y y', Rat.cast_one, one_mul]

set_option maxHeartbeats 400000 in
/-- The polarization law of the unit marking, given `CellsReadsSlitForm p 1`.
Source: `G34ModelRetainedMark.markOf_polarization`, `unitCoords_form`. -/
theorem unitMark_polarization (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    {t : Win} (hu : UnitPart slitPin t) (hcells : CellsReadsSlitForm p 1) :
    exteriorPower.map 2 (unitMark p seed hu).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
          (retainedSeedFibre seed).pol) =
      polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
        (retainedPrymFibre t).pol :=
  markOf_polarization seed (unitCoords p hu) ((Prym).nondegenerate _)
    (unitCoords_form p hu hcells _)

/-! ### The scale-`c` form -/

/-- The inverse shear `[[1, -X], [0, 1]]` of `G34ModelCoordinates.cellsShear`.
Source: `G34ModelCoordinates.cellsShear`. -/
def cellsShearInv : Matrix Idx Idx 𝕂 := Matrix.fromBlocks 1 (-cellsX) 0 1

set_option maxHeartbeats 400000 in
theorem cellsShear_mul_inv : cellsShear * cellsShearInv = 1 := by
  rw [cellsShear, cellsShearInv, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, neg_add_cancel, Matrix.fromBlocks_one]

set_option maxHeartbeats 400000 in
theorem cellsShearInv_mul : cellsShearInv * cellsShear = 1 := by
  rw [cellsShear, cellsShearInv, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, add_neg_cancel, Matrix.fromBlocks_one]

/-- The hyperbolic rescaling `[[1, 0], [0, c]]`.
Source: G34 v1.5, Proposition 7.1 (the scale `c`). -/
def cellsHyp (c : 𝕂) : Matrix Idx Idx 𝕂 := Matrix.fromBlocks 1 0 0 (c • 1)

set_option maxHeartbeats 400000 in
/-- For a real `c`, `[[1, 0], [0, c]]` multiplies `[[0, G], [-G, 0]]` by `c`.
Source: `Matrix.fromBlocks_multiply`. -/
theorem cellsHyp_form (c : 𝕂) (hs : star c = c) (G : Matrix (Fin 4) (Fin 4) 𝕂) :
    (cellsHyp c)ᴴ * Matrix.fromBlocks 0 G (-G) 0 * cellsHyp c =
      c • Matrix.fromBlocks 0 G (-G) 0 := by
  simp [cellsHyp, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul, hs]

set_option maxHeartbeats 400000 in
theorem cellsHyp_mul (a b : 𝕂) : cellsHyp a * cellsHyp b = cellsHyp (a * b) := by
  simp [cellsHyp, Matrix.fromBlocks_multiply, smul_smul, mul_comm]

set_option maxHeartbeats 400000 in
theorem cellsHyp_one : cellsHyp 1 = 1 := by
  rw [cellsHyp, one_smul, Matrix.fromBlocks_one]

/-- The similitude of the cells' form with multiplier `c`: the shear, `[[1, 0], [0, c]]`, the
inverse shear; it equals `[[1, (c - 1) X], [0, c]]`.
Source: `G34ModelCoordinates.cellsShear_form`; G34 v1.5, Proposition 7.1 (the scale `c`). -/
def cellsSimilitude (c : 𝕂) : Matrix Idx Idx 𝕂 := cellsShear * cellsHyp c * cellsShearInv

set_option maxHeartbeats 400000 in
/-- For a real `c`, `cellsSimilitude c` multiplies the cells' Gram matrix `ϑ S` by `c`.
Source: `G34ModelCoordinates.cellsShear_form`, `cellsHyp_form`, `cellsShear_mul_inv`. -/
theorem cellsSimilitude_form (c : 𝕂) (hs : star c = c) :
    (cellsSimilitude c)ᴴ * g34b_hGram * cellsSimilitude c = c • g34b_hGram := by
  have h1 : g34b_hGram = cellsShearInvᴴ * (cellsShearᴴ * g34b_hGram * cellsShear) *
      cellsShearInv := by
    have h := cellsShear_mul_inv
    calc g34b_hGram = (cellsShear * cellsShearInv)ᴴ * g34b_hGram *
        (cellsShear * cellsShearInv) := by
          rw [h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc (cellsSimilitude c)ᴴ * g34b_hGram * cellsSimilitude c =
      cellsShearInvᴴ * ((cellsHyp c)ᴴ * (cellsShearᴴ * g34b_hGram * cellsShear) * cellsHyp c) *
        cellsShearInv := by
        simp only [cellsSimilitude, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = c • (cellsShearInvᴴ * (cellsShearᴴ * g34b_hGram * cellsShear) * cellsShearInv) := by
        rw [cellsShear_form, cellsHyp_form c hs, Matrix.mul_smul, Matrix.smul_mul]
    _ = c • g34b_hGram := by rw [← h1]

set_option maxHeartbeats 400000 in
/-- Read through `cellsSimilitude c`, the cells' form is multiplied by `c`.
Source: `G34ModelCoordinates.form_mulVec`, `cellsSimilitude_form`. -/
theorem cellsForm_cellsSimilitude (c : 𝕂) (hs : star c = c) (u v : Idx → 𝕂) :
    cellsForm (cellsSimilitude c *ᵥ u) (cellsSimilitude c *ᵥ v) = c * cellsForm u v := by
  rw [cellsForm_apply, cellsForm_apply, form_mulVec, cellsSimilitude_form c hs,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

set_option maxHeartbeats 400000 in
theorem cellsSimilitude_inv_mul {c : 𝕂} (hc : c ≠ 0) :
    cellsSimilitude c⁻¹ * cellsSimilitude c = 1 := by
  simp only [cellsSimilitude, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc cellsShearInv cellsShear, cellsShearInv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (cellsHyp c⁻¹), cellsHyp_mul, inv_mul_cancel₀ hc, cellsHyp_one,
    Matrix.one_mul, cellsShear_mul_inv]

set_option maxHeartbeats 400000 in
theorem cellsSimilitude_injective {c : 𝕂} (hc : c ≠ 0) :
    Function.Injective (Matrix.toLin' (cellsSimilitude c)) := by
  intro u v h
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  have h' := congrArg (fun w ↦ cellsSimilitude c⁻¹ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, cellsSimilitude_inv_mul hc, Matrix.one_mulVec] using h'

set_option maxHeartbeats 400000 in
/-- `cellsSimilitude c` as a `K`-linear equivalence of `K⁸`, for `c ≠ 0`.
Source: `cellsSimilitude_injective`. -/
def cellsSimilitudeEquiv {c : 𝕂} (hc : c ≠ 0) : (Idx → 𝕂) ≃ₗ[𝕂] (Idx → 𝕂) :=
  LinearEquiv.ofInjectiveEndo (Matrix.toLin' (cellsSimilitude c)) (cellsSimilitude_injective hc)

theorem cellsSimilitudeEquiv_apply {c : 𝕂} (hc : c ≠ 0) (v : Idx → 𝕂) :
    cellsSimilitudeEquiv hc v = cellsSimilitude c *ᵥ v := by
  simp [cellsSimilitudeEquiv, Matrix.toLin'_apply]

theorem ratCast_ne_zero' {c : ℚ} (hc : c ≠ 0) : (c : 𝕂) ≠ 0 := Rat.cast_ne_zero.mpr hc

set_option maxHeartbeats 400000 in
/-- Scale-`c` unit coordinates: the unit coordinates followed by `cellsSimilitude c`.
Source: `unitCoords`, `cellsSimilitudeEquiv`. -/
def unitCoordsScaled (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0) {t : Win}
    (hu : UnitPart slitPin t) : HQ (retainedPrymFibre t).X 1 ≃ₗ[ℚ] (Idx → 𝕂) :=
  (unitCoords p hu).trans ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ)

set_option maxHeartbeats 400000 in
/-- The scale-`c` unit coordinates carry the quadratic action to multiplication by `ϑ`.
Source: `unitCoords_J` and the `K`-linearity of `cellsSimilitudeEquiv`. -/
theorem unitCoordsScaled_J (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    {t : Win} (hu : UnitPart slitPin t) (y : HQ (retainedPrymFibre t).X 1) :
    unitCoordsScaled p hc hu ((retainedPrymFibre t).W.J y) =
      (QuadraticAlgebra.omega : 𝕂) • unitCoordsScaled p hc hu y := by
  change cellsSimilitudeEquiv (ratCast_ne_zero' hc) (unitCoords p hu ((retainedPrymFibre t).W.J y)) =
    (QuadraticAlgebra.omega : 𝕂) • cellsSimilitudeEquiv (ratCast_ne_zero' hc) (unitCoords p hu y)
  rw [unitCoords_J, map_smul]

set_option maxHeartbeats 400000 in
/-- Under `CellsReadsSlitForm p c`, the scale-`c` unit coordinates carry the polarization form to
the `ϑ`-coefficient of the cells' form; no normalization of `c` is assumed.
Source: `unitCoords_form_mul`, `cellsForm_cellsSimilitude`. -/
theorem unitCoordsScaled_form (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    {t : Win} (hu : UnitPart slitPin t) (hcells : CellsReadsSlitForm p c)
    (hnd : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
      (retainedPrymFibre t).pol))
    (y y' : HQ (retainedPrymFibre t).X 1) :
    polarizationForm (torusCohomology_cupProductOf (retainedPrymFibre t).X) hnd y y' =
      (cellsForm (unitCoordsScaled p hc hu y) (unitCoordsScaled p hc hu y')).im := by
  rw [unitCoords_form_mul p hu c hcells hnd y y']
  change _ = (cellsForm (cellsSimilitudeEquiv (ratCast_ne_zero' hc) (unitCoords p hu y))
    (cellsSimilitudeEquiv (ratCast_ne_zero' hc) (unitCoords p hu y'))).im
  rw [cellsSimilitudeEquiv_apply, cellsSimilitudeEquiv_apply,
    cellsForm_cellsSimilitude _ (star_ratCast c)]

set_option maxHeartbeats 400000 in
/-- The scale-`c` unit marking `markOf seed (unitCoordsScaled p hc hu)`.
Source: `G34ModelRetainedMark.markOf`, `unitCoordsScaled`. -/
def unitMarkScaled (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (seed : wtr_Domain 4) {t : Win} (hu : UnitPart slitPin t) :
    HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] HQ (retainedPrymFibre t).X 1 :=
  markOf seed (unitCoordsScaled p hc hu)

theorem unitMarkScaled_eq (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (seed : wtr_Domain 4) {t : Win} (hu : UnitPart slitPin t) :
    unitMarkScaled p hc seed hu = markOf seed (unitCoordsScaled p hc hu) :=
  rfl

set_option maxHeartbeats 400000 in
/-- `G34ModelRetainedMark.markOf_quadratic` stated on the retained seed fibre, for any coordinates.
Source: `G34ModelRetainedMark.markOf_quadratic`. -/
theorem markOf_quadratic_retained (seed : wtr_Domain 4) {P : wtr_Variety 4}
    (Φ : HQ P.X 1 ≃ₗ[ℚ] (Idx → 𝕂))
    (hΦ : ∀ y, Φ (P.W.J y) = (QuadraticAlgebra.omega : 𝕂) • Φ y)
    (x : HQ (retainedSeedFibre seed).X 1) :
    markOf seed Φ ((retainedSeedFibre seed).W.J x) = P.W.J (markOf seed Φ x) :=
  markOf_quadratic seed Φ hΦ x

set_option maxHeartbeats 400000 in
/-- The quadratic law of the scale-`c` unit marking.
Source: `G34ModelRetainedMark.markOf_quadratic`, `unitCoordsScaled_J`. -/
theorem unitMarkScaled_quadratic (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) {t : Win} (hu : UnitPart slitPin t)
    (x : HQ (retainedSeedFibre seed).X 1) :
    unitMarkScaled p hc seed hu ((retainedSeedFibre seed).W.J x) =
      (retainedPrymFibre t).W.J (unitMarkScaled p hc seed hu x) := by
  rw [unitMarkScaled_eq]
  exact markOf_quadratic_retained seed (unitCoordsScaled p hc hu) (unitCoordsScaled_J p hc hu) x

set_option maxHeartbeats 400000 in
/-- The polarization law of the scale-`c` unit marking, given `CellsReadsSlitForm p c`.
Source: `G34ModelRetainedMark.markOf_polarization`, `unitCoordsScaled_form`. -/
theorem unitMarkScaled_polarization (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) {t : Win} (hu : UnitPart slitPin t)
    (hcells : CellsReadsSlitForm p c) :
    exteriorPower.map 2 (unitMarkScaled p hc seed hu).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
          (retainedSeedFibre seed).pol) =
      polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
        (retainedPrymFibre t).pol :=
  markOf_polarization (P := retainedPrymFibre t) seed (unitCoordsScaled p hc hu)
    ((Prym).nondegenerate _)
    (unitCoordsScaled_form p hc hu hcells _)

/-! ### The full marking -/

open scoped Classical in
set_option maxHeartbeats 400000 in
/-- A full retained marking: `unitMark` on the unit part, the explicit marking `off` elsewhere.
Source: `unitMark`. -/
def gluedMark (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed) : G34RetainedPeriodPin.Marking seed :=
  fun t ↦ if hu : UnitPart slitPin t then unitMark p seed hu else off t

open scoped Classical in
/-- On the unit part, `gluedMark` is `unitMark`.
Source: `gluedMark`, `dif_pos`. -/
theorem gluedMark_of_unit (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed) {t : Win} (hu : UnitPart slitPin t) :
    gluedMark p seed off t = unitMark p seed hu :=
  dif_pos hu

open scoped Classical in
/-- Off the unit part, `gluedMark` is the explicit marking `off`.
Source: `gluedMark`, `dif_neg`. -/
theorem gluedMark_of_not_unit (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed) {t : Win} (hu : ¬ UnitPart slitPin t) :
    gluedMark p seed off t = off t :=
  dif_neg hu

set_option maxHeartbeats 400000 in
/-- The quadratic-action binder `hJ` for `gluedMark`, given it for `off`.
Source: `unitMark_quadratic`. -/
theorem gluedMark_quadratic (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed)
    (hoff : G34RetainedPeriodPin.RespectsQuadraticAction off) :
    G34RetainedPeriodPin.RespectsQuadraticAction (gluedMark p seed off) := by
  intro t x
  by_cases hu : UnitPart slitPin t
  · rw [gluedMark_of_unit p seed off hu]
    exact unitMark_quadratic p seed hu x
  · rw [gluedMark_of_not_unit p seed off hu]
    exact hoff t x

set_option maxHeartbeats 400000 in
/-- The polarization binder `hpol` for `gluedMark`, given it for `off` and
`CellsReadsSlitForm p 1`.
Source: `unitMark_polarization`. -/
theorem gluedMark_polarization (p : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (off : G34RetainedPeriodPin.Marking seed)
    (hoff : G34RetainedPeriodPin.RespectsPolarization off)
    (hcells : CellsReadsSlitForm p 1) :
    G34RetainedPeriodPin.RespectsPolarization (gluedMark p seed off) := by
  intro t
  by_cases hu : UnitPart slitPin t
  · rw [gluedMark_of_unit p seed off hu]
    exact unitMark_polarization p seed hu hcells
  · rw [gluedMark_of_not_unit p seed off hu]
    exact hoff t

/-! ### At the joint instance -/

set_option maxHeartbeats 400000 in
/-- The retained marking at the joint instance: `unitMark` of `jointAppendixCells` at the
retained seed on the unit part, and the bare choice `G34ActualPins.retainedMarking` elsewhere.
Source: `gluedMark`, `G34ActualJointMark.jointAppendixCells`. -/
def jointRetainedMark : G34RetainedPeriodPin.Marking G34ActualPins.retainedSeed :=
  gluedMark G34ActualJointMark.jointAppendixCells G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking

set_option maxHeartbeats 400000 in
/-- On the unit part, the joint retained marking is the non-choice composite
`compare ∘ transport ∘ referenceMarkOf jointAppendixCells`.
Source: `gluedMark_of_unit`, `unitMark_apply`. -/
theorem jointRetainedMark_of_unit {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    jointRetainedMark t = unitMark G34ActualJointMark.jointAppendixCells G34ActualPins.retainedSeed hu :=
  gluedMark_of_unit _ _ _ hu

set_option maxHeartbeats 400000 in
/-- The binder `hJ` at the joint instance.
Source: `gluedMark_quadratic`, `G34ActualPins.retainedMarking_quadratic`. -/
theorem jointRetainedMark_quadratic :
    G34RetainedPeriodPin.RespectsQuadraticAction jointRetainedMark :=
  gluedMark_quadratic _ _ _ G34ActualPins.retainedMarking_quadratic

set_option maxHeartbeats 400000 in
/-- The binder `hpol` at the joint instance, given the scale-`1` premise
`CellsReadsSlitForm jointAppendixCells 1`. If the actual scale of Proposition 7.1 is not `1`, the
premise is false and this statement is vacuous; `jointRetainedMarkScaled_polarization` avoids the
normalization.
Source: `gluedMark_polarization`, `G34ActualPins.retainedMarking_polarization`. -/
theorem jointRetainedMark_polarization
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells 1) :
    G34RetainedPeriodPin.RespectsPolarization jointRetainedMark :=
  gluedMark_polarization _ _ _ G34ActualPins.retainedMarking_polarization hcells

/-! ### The scale-`c` full marking -/

open scoped Classical in
set_option maxHeartbeats 400000 in
/-- A full retained marking at scale `c`: `unitMarkScaled` on the unit part, `off` elsewhere.
Source: `unitMarkScaled`. -/
def gluedMarkScaled (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ} (hc : c ≠ 0)
    (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed) :
    G34RetainedPeriodPin.Marking seed :=
  fun t ↦ if hu : UnitPart slitPin t then unitMarkScaled p hc seed hu else off t

open scoped Classical in
/-- On the unit part, `gluedMarkScaled` is `unitMarkScaled`.
Source: `gluedMarkScaled`, `dif_pos`. -/
theorem gluedMarkScaled_of_unit (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed) {t : Win}
    (hu : UnitPart slitPin t) : gluedMarkScaled p hc seed off t = unitMarkScaled p hc seed hu :=
  dif_pos hu

open scoped Classical in
/-- Off the unit part, `gluedMarkScaled` is `off`.
Source: `gluedMarkScaled`, `dif_neg`. -/
theorem gluedMarkScaled_of_not_unit (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed) {t : Win}
    (hu : ¬ UnitPart slitPin t) : gluedMarkScaled p hc seed off t = off t :=
  dif_neg hu

set_option maxHeartbeats 400000 in
/-- The binder `hJ` for `gluedMarkScaled`, given it for `off`.
Source: `unitMarkScaled_quadratic`. -/
theorem gluedMarkScaled_quadratic (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed)
    (hoff : G34RetainedPeriodPin.RespectsQuadraticAction off) :
    G34RetainedPeriodPin.RespectsQuadraticAction (gluedMarkScaled p hc seed off) := by
  intro t x
  by_cases hu : UnitPart slitPin t
  · rw [gluedMarkScaled_of_unit p hc seed off hu]
    exact unitMarkScaled_quadratic p hc seed hu x
  · rw [gluedMarkScaled_of_not_unit p hc seed off hu]
    exact hoff t x

set_option maxHeartbeats 400000 in
/-- The binder `hpol` for `gluedMarkScaled`, given it for `off` and `CellsReadsSlitForm p c`.
Source: `unitMarkScaled_polarization`. -/
theorem gluedMarkScaled_polarization (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed)
    (hoff : G34RetainedPeriodPin.RespectsPolarization off) (hcells : CellsReadsSlitForm p c) :
    G34RetainedPeriodPin.RespectsPolarization (gluedMarkScaled p hc seed off) := by
  intro t
  by_cases hu : UnitPart slitPin t
  · rw [gluedMarkScaled_of_unit p hc seed off hu]
    exact unitMarkScaled_polarization p hc seed hu hcells
  · rw [gluedMarkScaled_of_not_unit p hc seed off hu]
    exact hoff t

set_option maxHeartbeats 400000 in
/-- The retained marking at the joint instance at scale `c`: `unitMarkScaled` of
`jointAppendixCells` on the unit part, the bare choice `G34ActualPins.retainedMarking` elsewhere.
Source: `gluedMarkScaled`, `G34ActualJointMark.jointAppendixCells`. -/
def jointRetainedMarkScaled {c : ℚ} (hc : c ≠ 0) :
    G34RetainedPeriodPin.Marking G34ActualPins.retainedSeed :=
  gluedMarkScaled G34ActualJointMark.jointAppendixCells hc G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking

set_option maxHeartbeats 400000 in
/-- The binder `hJ` at the joint instance at scale `c`, with no premise.
Source: `gluedMarkScaled_quadratic`, `G34ActualPins.retainedMarking_quadratic`. -/
theorem jointRetainedMarkScaled_quadratic {c : ℚ} (hc : c ≠ 0) :
    G34RetainedPeriodPin.RespectsQuadraticAction (jointRetainedMarkScaled hc) :=
  gluedMarkScaled_quadratic _ hc _ _ G34ActualPins.retainedMarking_quadratic

set_option maxHeartbeats 400000 in
/-- The binder `hpol` at the joint instance at scale `c`, given
`CellsReadsSlitForm jointAppendixCells c` (Proposition 7.1, `K`-linear branch) for any nonzero
rational `c`; no normalization `c = 1` is assumed.
Source: `gluedMarkScaled_polarization`, `G34ActualPins.retainedMarking_polarization`. -/
theorem jointRetainedMarkScaled_polarization {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) :
    G34RetainedPeriodPin.RespectsPolarization (jointRetainedMarkScaled hc) :=
  gluedMarkScaled_polarization _ hc _ _ G34ActualPins.retainedMarking_polarization hcells

/-! ### The unit germ -/

set_option maxHeartbeats 400000 in
/-- At the actual slit pin, every retained point in the unit germ lies in the unit part.
Source: `g34_hscale_unitGerm`. -/
theorem unitPart_of_unitGerm {t : Win} (h : t.val ∈ g34UnitGerm) :
    UnitPart G34ActualPins.slitComparison t :=
  g34_hscale_unitGerm t.val ⟨t.2, h⟩

#print axioms slitSegment
#print axioms unitCoords
#print axioms unitMark
#print axioms unitCoords_J
#print axioms unitMark_quadratic
#print axioms unitCoords_form
#print axioms unitMark_polarization
#print axioms gluedMark_quadratic
#print axioms gluedMark_polarization
#print axioms jointRetainedMark_quadratic
#print axioms jointRetainedMark_polarization
#print axioms cellsSimilitude_form
#print axioms unitCoordsScaled_form
#print axioms unitMarkScaled_polarization
#print axioms jointRetainedMarkScaled_quadratic
#print axioms jointRetainedMarkScaled_polarization
#print axioms unitPart_of_unitGerm

end HodgeLean.Foundations.Program.G34Native.G34RetainedMarkNonchoice
