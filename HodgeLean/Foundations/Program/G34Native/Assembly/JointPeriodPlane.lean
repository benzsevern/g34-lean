module

public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodScaled
public import HodgeLean.Foundations.Program.G34Native.Assembly.PositivePart
public import HodgeLean.Foundations.Program.VariationHodgePeriod

/-! # The flat plane formula of the scale-`c` joint period on the unit part (unit FM-2b)

`jointPeriodScaled_plane_unit`: at a retained point `t` of the unit part, with `b = t / r` the
rescaled point (`unitBase hu`), the graph plane of the period `jointPeriodScaled hc hcells t`, read
in the cells coordinates through the model coordinates and the inverse similitude
`cellsSimilitude c⁻¹`, is the flat transport to the reference `ref` of the Hodge filtration
`F¹_b` of the slit variation, read through the marking of the joint appendix pin:

`weil_F(period t).map ((S⁻¹ ∘ modelCoords) ⊗ ℂ ∘ homologyEquiv) =
  (p.marking ⊗ ℂ) ((L.flatTransport posPart _ b ref) (F¹_b))`,

with `S = cellsSimilitudeEquiv c` and `p = jointAppendixCells`. The right side is the value at `b`
of `d1_periodMap D.variation posPart _ ref · 1` (definition `d1_periodMap`, branch `b ∈ posPart`),
read through `p.marking`; FM-3 reads `han` off it.

Route: on the unit part `jointRetainedMarkScaled hc t = markOf seed (unitCoordsScaled …)`
(`gluedMarkScaled_of_unit`, `unitMarkScaled_eq`); `jointPeriodScaled_filtration` (FM-1) is then
pulled back along the four factors of `unitCoordsScaled`: the cast `fibreCast (unitPoint_eq hu)`
(`b60c_F_map_fibreCast_symm`, a `subst` lemma), the slit comparison (`compare_filtration`), the
segment transport (`transport_unitPath_symm_eq_flatTransport`, from FM-2a's
`unitPath_class_eq_classIn` route through `e1bor_mk_eq_classIn` on the reversed segment), and the
similitude.

Statement form: the model side can be written as `(cellsSimilitude c ∘ modelCoords) ⊗ ℂ`. Since
`unitCoordsScaled = cellsSimilitude c ∘ unitCoords` and `markOf seed Φ = Φ⁻¹ ∘ modelCoords`, the
similitude enters the model side inverted.

Independent of the FM-0 ruling. No assembly binder is edited here.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34JointPeriodPlane

open G34RetainedMarkNonchoice G34JointPeriodScaled G34PositivePart G34ModelCoordinates
open G34ModelRetainedMark
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "𝕂" => QuadraticAlgebra ℚ (-3) 0
local notation "Idx" => (Fin 4 ⊕ Fin 4)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)

/-! ### Submodule images along base-changed rational equivalences -/

section Generic

variable {A B K : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup K] [Module ℚ K]

/-- The image along the base change of a composite of rational equivalences is the iterated image.
Source: `Submodule.map_comp`, `LinearMap.baseChange_comp`. -/
theorem map_baseChange_trans (X : Submodule ℂ (ℂ ⊗[ℚ] A)) (e : A ≃ₗ[ℚ] B) (f : B ≃ₗ[ℚ] K) :
    X.map ((e.trans f).toLinearMap.baseChange ℂ) =
      (X.map (e.toLinearMap.baseChange ℂ)).map (f.toLinearMap.baseChange ℂ) := by
  rw [← Submodule.map_comp, ← LinearMap.baseChange_comp]
  rfl

variable {C : Type*} [AddCommGroup C] [Module ℚ C] in
/-- The image along the base change of a fourfold composite of rational equivalences is the
iterated image.
Source: `map_baseChange_trans`. -/
theorem map_baseChange_trans₄ {E : Type*} [AddCommGroup E] [Module ℚ E]
    (X : Submodule ℂ (ℂ ⊗[ℚ] A)) (a : A ≃ₗ[ℚ] B) (b : B ≃ₗ[ℚ] C) (c : C ≃ₗ[ℚ] E)
    (d : E ≃ₗ[ℚ] K) :
    X.map ((((a.trans b).trans c).trans d).toLinearMap.baseChange ℂ) =
      (((X.map (a.toLinearMap.baseChange ℂ)).map (b.toLinearMap.baseChange ℂ)).map
        (c.toLinearMap.baseChange ℂ)).map (d.toLinearMap.baseChange ℂ) := by
  rw [map_baseChange_trans, map_baseChange_trans, map_baseChange_trans]

/-- If `X` maps onto `Y` along `e ⊗ ℂ`, then `Y` maps onto `X` along `e⁻¹ ⊗ ℂ`.
Source: `LinearMap.baseChange_comp`, `LinearMap.baseChange_id`. -/
theorem map_baseChange_symm_of_map {X : Submodule ℂ (ℂ ⊗[ℚ] A)} {Y : Submodule ℂ (ℂ ⊗[ℚ] B)}
    (e : A ≃ₗ[ℚ] B) (h : X.map (e.toLinearMap.baseChange ℂ) = Y) :
    Y.map (e.symm.toLinearMap.baseChange ℂ) = X := by
  have hid : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
    ext x
    simp
  rw [← h, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hid, LinearMap.baseChange_id,
    Submodule.map_id]

/-- Reading a marking `μ ≫ φ⁻¹` back through `φ`: if `V` maps onto `Y` along `(μ ≫ φ⁻¹) ⊗ ℂ`, then
`V` maps along `μ ⊗ ℂ` onto the image of `Y` along `φ ⊗ ℂ`.
Source: `LinearMap.baseChange_comp`, `LinearEquiv.apply_symm_apply`. -/
theorem map_baseChange_of_trans_symm {V : Submodule ℂ (ℂ ⊗[ℚ] A)} {Y : Submodule ℂ (ℂ ⊗[ℚ] B)}
    (μ : A ≃ₗ[ℚ] K) (φ : B ≃ₗ[ℚ] K) (h : V.map ((μ.trans φ.symm).toLinearMap.baseChange ℂ) = Y) :
    V.map (μ.toLinearMap.baseChange ℂ) = Y.map (φ.toLinearMap.baseChange ℂ) := by
  have hμ : φ.toLinearMap ∘ₗ (μ.trans φ.symm).toLinearMap = μ.toLinearMap := by
    ext x
    simp
  rw [← h, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hμ]

/-- Mapping along `(ψ ≫ S) ⊗ ℂ` and then along `S⁻¹ ⊗ ℂ` is mapping along `ψ ⊗ ℂ`.
Source: `map_baseChange_trans`, `LinearEquiv.self_trans_symm`. -/
theorem map_baseChange_trans_symm_cancel (Y : Submodule ℂ (ℂ ⊗[ℚ] A)) (ψ : A ≃ₗ[ℚ] B)
    (S : B ≃ₗ[ℚ] B) :
    (Y.map ((ψ.trans S).toLinearMap.baseChange ℂ)).map (S.symm.toLinearMap.baseChange ℂ) =
      Y.map (ψ.toLinearMap.baseChange ℂ) := by
  rw [map_baseChange_trans, ← map_baseChange_trans _ S, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, Submodule.map_id]

end Generic

/-! ### The cast between equal retained points -/

set_option maxHeartbeats 400000 in
/-- The inverse cast between equal retained points carries the selected Hodge filtration to the
selected Hodge filtration.
Source: `G34RetainedMarkNonchoice.fibreCast` (`Eq.rec`). -/
theorem b60c_F_map_fibreCast_symm {t t' : Win} (h : t = t') :
    (b60c_F (retainedPrymFibre t')).map ((fibreCast h).symm.toLinearMap.baseChange ℂ) =
      b60c_F (retainedPrymFibre t) := by
  subst h
  show (b60c_F (retainedPrymFibre t)).map
    ((LinearEquiv.refl ℚ (HQ (retainedPrymFibre t).X 1)).symm.toLinearMap.baseChange ℂ) = _
  rw [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
    Submodule.map_id]

/-! ### The actual slit datum -/

set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
set_option hygiene false in
local notation "ref" =>
  boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L

/-- The reference of the actual slit datum, as a point of the positive region.
Source: `G34PositivePart.ref_mem_posPart`. -/
def refPos : posPart := ⟨ref, ref_mem_posPart (slitPin := G34ActualPins.slitComparison)⟩

example : refPos.val = ref := rfl

/-- The rescaled point of a retained point of the unit part, as a point of the positive region.
Source: `G34PositivePart.unitBase_mem_posPart`. -/
def unitBasePos {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) : posPart :=
  ⟨unitBase hu, unitBase_mem_posPart hu⟩

example {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    (unitBasePos hu).val = unitBase hu := rfl

set_option maxHeartbeats 400000 in
/-- The class of the reversed segment `unitPath hu` is the class of the positive region from the
rescaled point back to the reference.
Source: `e1bor_mk_eq_classIn`, `G34PositivePart.unitPath_mem_posPart`. -/
theorem unitPath_symm_class_eq_classIn {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    Path.Homotopic.Quotient.mk (unitPath hu).symm =
      d1_LocalSystem.classIn posPart posPart_isSimplyConnected (unitBasePos hu) refPos :=
  e1bor_mk_eq_classIn posPart posPart_isSimplyConnected (unitBase_mem_posPart hu)
    (ref_mem_posPart (slitPin := G34ActualPins.slitComparison)) (unitPath hu).symm
    (fun s ↦ unitPath_mem_posPart hu (unitInterval.symm s))

set_option maxHeartbeats 400000 in
/-- Transport along the reversed segment is the inverse of transport along the segment.
Source: `d1_LocalSystem.d1per_transport_trans`, `d1_LocalSystem.d1per_transport_refl`,
`Path.Homotopic.Quotient.symm_trans`. -/
theorem transport_unitPath_symm {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    (L).transport (Path.Homotopic.Quotient.mk (unitPath hu).symm) =
      ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm := by
  ext x
  rw [LinearEquiv.eq_symm_apply, ← d1_LocalSystem.d1per_transport_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans]
  exact d1_LocalSystem.d1per_transport_refl _ _ x

set_option maxHeartbeats 400000 in
/-- The flat trivialisation over the positive region from the rescaled point to the reference is
the base change of the inverse segment transport.
Source: `unitPath_symm_class_eq_classIn`, `transport_unitPath_symm`,
`d1_LocalSystem.flatTransport`. -/
theorem flatTransport_eq_transport_symm {t : Win}
    (hu : UnitPart G34ActualPins.slitComparison t) :
    ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePos hu) refPos).toLinearMap =
      ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm.toLinearMap.baseChange ℂ := by
  rw [← transport_unitPath_symm hu, unitPath_symm_class_eq_classIn hu]
  rfl

/-! ### The plane formula -/

set_option maxHeartbeats 400000 in
/-- On the unit part, the scale-`c` unit coordinates carry the selected Hodge filtration to the flat
transport of `F¹` at the rescaled point, read through the marking of the joint appendix pin and the
similitude `cellsSimilitude c`.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`, `b60c_F_map_fibreCast_symm`,
`flatTransport_eq_transport_symm`, `G34RetainedMarkNonchoice.unitCoordsScaled`. -/
theorem b60c_F_map_unitCoords {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    (b60c_F (retainedPrymFibre t)).map
        ((unitCoords G34ActualJointMark.jointAppendixCells hu).toLinearMap.baseChange ℂ) =
      (((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePos hu) refPos).toLinearMap).map
          (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ) := by
  have hc := (D).compare_filtration (unitBase hu) (unitBase_re_pos hu)
  have hcmp := map_baseChange_symm_of_map _ hc
  have hcast := b60c_F_map_fibreCast_symm (unitPoint_eq hu)
  refine (map_baseChange_trans₄ (b60c_F (retainedPrymFibre t)) (fibreCast (unitPoint_eq hu)).symm
    ((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
    ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
    G34ActualJointMark.jointAppendixCells.marking).trans ?_
  rw [hcast, flatTransport_eq_transport_symm hu]
  exact congrArg (fun X : Submodule ℂ (ℂ ⊗[ℚ] (L).fiber (unitBase hu)) ↦ (X.map
    (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm.toLinearMap.baseChange ℂ)).map
      (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ)) hcmp

set_option maxHeartbeats 400000 in
/-- **FM-2b.** The flat plane formula of the scale-`c` joint period on the unit part: the graph
plane of `jointPeriodScaled hc hcells t`, read in the cells coordinates through
`cellsSimilitude c⁻¹ ∘ modelCoords retainedSeed` and the homology identification, is the flat
transport of `F¹` from the rescaled point `t / r` to the reference over the positive region, read
through the marking of the joint appendix pin. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof
of Theorem `thm:transfer`, TeX l.369 (period map from one marking transported over a simply
connected polydisc; checked against source); `jointPeriodScaled_filtration` (FM-1),
`unitPath_class_eq_classIn` route (FM-2a), `MarkedDiagonalIntegralDataOf.compare_filtration`. -/
theorem jointPeriodScaled_plane_unit {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) {t : Win}
    (hu : UnitPart G34ActualPins.slitComparison t) :
    (weil_period_F (weil_period_normalization 3 1)
        (wtr_toMat 4 (jointPeriodScaled hc hcells t))).map
      (((modelCoords G34ActualPins.retainedSeed).trans
          ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).toLinearMap.baseChange
            ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap) =
      (((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePos hu) refPos).toLinearMap).map
          (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ) := by
  have hF : (weil_period_F (weil_period_normalization 3 1)
      (wtr_toMat 4 (jointPeriodScaled hc hcells t))).map
        ((jointRetainedMarkScaled hc t).toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap) =
      b60c_F (retainedPrymFibre t) :=
    jointPeriodScaled_filtration hc hcells t
  have hm : jointRetainedMarkScaled hc t =
      markOf G34ActualPins.retainedSeed
        (unitCoordsScaled G34ActualJointMark.jointAppendixCells hc hu) :=
    gluedMarkScaled_of_unit G34ActualJointMark.jointAppendixCells hc G34ActualPins.retainedSeed
      G34ActualPins.retainedMarking hu
  rw [hm] at hF
  have h1 := map_baseChange_of_trans_symm (modelCoords G34ActualPins.retainedSeed)
    (unitCoordsScaled G34ActualJointMark.jointAppendixCells hc hu)
    ((Submodule.map_comp _ _ _).symm.trans hF)
  refine (Submodule.map_comp _ _ _).trans ?_
  rw [map_baseChange_trans]
  refine (congrArg (fun X ↦ X.map
    (((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm.toLinearMap.baseChange
      ℂ)) h1).trans ?_
  exact (map_baseChange_trans_symm_cancel _ (unitCoords G34ActualJointMark.jointAppendixCells hu)
    ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ)).trans
      (b60c_F_map_unitCoords hu)

#print axioms map_baseChange_trans
#print axioms map_baseChange_trans₄
#print axioms map_baseChange_symm_of_map
#print axioms map_baseChange_of_trans_symm
#print axioms map_baseChange_trans_symm_cancel
#print axioms b60c_F_map_fibreCast_symm
#print axioms unitPath_symm_class_eq_classIn
#print axioms transport_unitPath_symm
#print axioms flatTransport_eq_transport_symm
#print axioms b60c_F_map_unitCoords
#print axioms jointPeriodScaled_plane_unit

end HodgeLean.Foundations.Program.G34Native.G34JointPeriodPlane
