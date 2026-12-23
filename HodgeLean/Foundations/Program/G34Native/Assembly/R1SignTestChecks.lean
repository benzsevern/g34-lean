module

public import HodgeLean.Foundations.Program.G34Native.Assembly.DualTransportChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedE4TransportBridge
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualAppendixPin

import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWinding

/-! # R1 sign test: variance of the meridian transport at Appendix `j = 6`

The decisive test, computed at Appendix `j = 6` (paper pair `[5,6]`, Lean index `5`, `rk N₅ = 1`,
`k₅ = 1`).

* Ambient level, computed with no open premise: the inverse of the continuation transport of the
  full-base period lattice along the powered meridian is the period mark of the inverse compact
  lift (E4 bridge plus `b6m_H1Equiv` functoriality), the anchor reading `atAnchor` of a compact
  lift is that same inverse homeomorphism moved along the anchor cover equality, and the
  contragredient transport of the ambient dual local system is pullback along it.
* Prym level, with `hperiod` and `hdual` as premises (the Prym descent of the ambient statement):
  the chained transport of the actual reference VHS is `x ↦ x + (−6) • N_j x` in the Appendix A
  marking, which is the antecedent form of `hframe_compat_scalarExtension` in `Assembly.Top`.
* At `j = 6` on the basis vector `b₇` (`Sum.inr 2`): coordinate `b₃` (`Sum.inl 2`) is `−12`;
  the opposite variance `1 + 6 • N₅` would give `+12`.

Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedReferencePrymEndpoint (boundaryAnchor index comparison marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "AmbientPeriods" => fullBasePeriods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "Dref" => centreCover referenceParameter
local notation "sixthLoop" => Path.Homotopic.Quotient.mk
  (boundary_loop (fun _ ↦ markedRootPlumbingReference) (5 : Fin 17))
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)

namespace R1SignTestChecks

/-! ## Ambient level (computed, no open premise) -/

set_option maxHeartbeats 400000 in
/-- Step (2) inverted: the inverse of the continuation transport of the full-base period lattice
along the powered sixth meridian is the period mark of the inverse compact lift.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 (checked against source);
`g34_e4_fullBase_period_transport_eq_compactLift` and `b6m_H1Equiv_symm_aux`. -/
theorem ambient_inverse_transport_eq_inverse_lift (E : CompactLift Cover hCover 5)
    (x : b3_periodLattice ℂ (Dref).C) :
    ((AmbientPeriods).transport sixthLoop).symm x =
      retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm x := by
  apply ((AmbientPeriods).transport sixthLoop).injective
  refine (((AmbientPeriods).transport sixthLoop).apply_symm_apply x).trans ?_
  refine Eq.symm ((g34_e4_fullBase_period_transport_eq_compactLift
    MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
    (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual) hCover 5 E _).trans ?_)
  change CommonPrymVariation.periodMark Dref (b6m_H1Equiv E.val
      ((CommonPrymVariation.periodMark Dref).symm (CommonPrymVariation.periodMark Dref
        (b6m_H1Equiv E.val.symm ((CommonPrymVariation.periodMark Dref).symm x))))) = x
  rw [LinearEquiv.symm_apply_apply, ← b6m_H1Equiv_symm_aux, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- Step (4) at the ambient level: the contragredient transport of the dual of the full-base
period lattice along the powered sixth meridian is pullback along the period mark of the inverse
compact lift.
Source: `b2b_dualTransport_apply` (Deligne, LNM 163, I.1) and
`ambient_inverse_transport_eq_inverse_lift`. -/
theorem ambient_dual_transport_eq_pullback_inverse_lift (E : CompactLift Cover hCover 5)
    (φ : b2b_dual (b3_periodLattice ℂ (Dref).C)) :
    (b2b_dualLocalSystem AmbientPeriods).transport sixthLoop φ =
      φ ∘ₗ (retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm).toLinearMap := by
  refine (b2b_dualTransport_apply (AmbientPeriods) sixthLoop φ).trans ?_
  refine LinearMap.ext fun x ↦ ?_
  exact congrArg φ (ambient_inverse_transport_eq_inverse_lift E x)

/-- The inverse of a deck-equivariant self-homeomorphism, moved along an equality of covers.
This has the shape of `MarkedReferenceMeridianGeometry.atAnchor`.
Source: `MarkedReferenceMeridianGeometry.atAnchor`. -/
def inverseOnCover {C C' : GaloisCurveCover PrintedReflectionGroup 20} (hc : C = C')
    (e : C.C ≃ₜ C.C) (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    {m : C'.C ≃ₜ C'.C // ∀ (g : PrintedReflectionGroup) x, m (g • x) = g • m x} := by
  have hinv (g : PrintedReflectionGroup) (x : C.C) :
      e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  exact hc ▸ ⟨e.symm, hinv⟩

/-- The period-lattice identification along an equality of covers.
Source: `Eq.rec` on `GaloisCurveCover`. -/
def coverCast {C C' : GaloisCurveCover PrintedReflectionGroup 20} (hc : C = C') :
    b3_periodLattice ℂ C.C ≃ₗ[ℤ] b3_periodLattice ℂ C'.C :=
  hc ▸ LinearEquiv.refl ℤ _

example {C : GaloisCurveCover PrintedReflectionGroup 20} (x : b3_periodLattice ℂ C.C) :
    coverCast (rfl : C = C) x = x := rfl

example {C : GaloisCurveCover PrintedReflectionGroup 20} (e : C.C ≃ₜ C.C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) (x : C.C) :
    (inverseOnCover (rfl : C = C) e he).val x = e.symm x := rfl

set_option maxHeartbeats 400000 in
/-- The period mark of the moved inverse is the moved period mark of the inverse.
Source: `retainedCoverPeriodMark` and `Eq.rec`. -/
theorem inverseOnCover_periodMark {C C' : GaloisCurveCover PrintedReflectionGroup 20}
    (hc : C = C') (e : C.C ≃ₜ C.C) (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (x : b3_periodLattice ℂ C.C) :
    retainedCoverPeriodMark (C := C') (D := C') (inverseOnCover hc e he).val (coverCast hc x) =
      coverCast hc (retainedCoverPeriodMark (C := C) (D := C) e.symm x) := by
  subst hc
  rfl

/-- The anchor cover is the reference centre cover.
Source: `MarkedReferencePrymEndpoint.centre_eq`. -/
theorem anchor_cover_eq (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) : Dref = (Geo).cover (index D) :=
  href ▸ MarkedReferencePrymEndpoint.centre_eq D hr

set_option maxHeartbeats 400000 in
/-- Step (3) at the ambient level: the anchor reading `atAnchor` of a compact lift acts on periods
as the inverse compact lift, through the cover identification. Read with
`ambient_inverse_transport_eq_inverse_lift`, this is the ambient form of `hperiod`: the anchor
mark of the lift is the inverse continuation transport.
Source: the definition of `MarkedReferenceMeridianGeometry.atAnchor`. -/
theorem anchor_periodMark_eq_inverse_lift (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (E : CompactLift Cover hCover 5)
    (x : b3_periodLattice ℂ (Dref).C) :
    retainedCoverPeriodMark (C := (Geo).cover (index D)) (D := (Geo).cover (index D))
        (atAnchor D hr href E).val (coverCast (anchor_cover_eq D hr href) x) =
      coverCast (anchor_cover_eq D hr href)
        (retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm x) := by
  have key := inverseOnCover_periodMark (anchor_cover_eq D hr href) E.val E.property.2.2 x
  unfold inverseOnCover at key
  unfold MarkedReferenceMeridianGeometry.atAnchor
  exact key

/-! ## Step (1) on the basis vector `b₇` at `j = 6` -/

set_option maxHeartbeats 400000 in
/-- The signed entry: coordinate `b₃` of `(1 + (−6) • N₅) b₇` is `−12`.
Source: G34 v1.5, Appendix A, block `X₆` (checked against source). -/
theorem sixth_signed_entry :
    ((1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (Sum.inl 2) (Sum.inr 2) +
      (-(markedRootPlumbingCenterOrder : ParabolicK)) * g34b_N 5 (Sum.inl 2) (Sum.inr 2)).re =
        -12 := by
  decide +kernel

set_option maxHeartbeats 400000 in
/-- Falsifier: the opposite variance `1 + 6 • N₅` gives `+12`, not `−12`, at the same entry.
Source: G34 v1.5, Appendix A, block `X₆` (checked against source). -/
theorem sixth_opposite_sign_entry :
    ((1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (Sum.inl 2) (Sum.inr 2) +
      (markedRootPlumbingCenterOrder : ParabolicK) * g34b_N 5 (Sum.inl 2) (Sum.inr 2)).re =
        12 := by
  decide +kernel

set_option maxHeartbeats 400000 in
/-- Step (1) on `b₇`: the anchor reading of the sixth compact lift moves `b₇` by `−12 b₃`.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A (checked against source);
`compact_lift_column_in_selected_frame`. -/
theorem sixth_lift_column_entry (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (E : CompactLift Cover hCover 5) :
    let cmp := comparison D (marked_reference_prym_based_match D)
    let y := cmp.symm (markedReferencePrymRationalCoordinates.symm
      (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2)))
    let A := atAnchor D hr href E
    (markedReferencePrymRationalCoordinates
      (cmp (MarkedReferencePrymMotion.transport (a := index D) (b := index D) A.val A.property y))
        (Sum.inl 2)).re = -12 := by
  have h := MarkedActualPoweredBraidColumns.compact_lift_column_in_selected_frame D hr href 5
    (Sum.inr 2) E
  refine (congrArg (fun w : (Fin 4 ⊕ Fin 4) → ParabolicK ↦ (w (Sum.inl 2)).re) h).trans ?_
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  exact sixth_signed_entry

end R1SignTestChecks

/-! ## Prym level (premises `hperiod`, `hdual`) -/

local notation "slitPin" => G34ActualPins.slitComparison
local notation "curvePin" => G34ActualPins.curvePeriodMarks
local notation "unitData" => G34ActualPins.slitComparison.data
local notation "SD" => MarkedPhiPoweredTransportSplit.rootData unitData
local notation "ref" => boundaryAnchor SD
set_option quotPrecheck false in
local notation "L" => (SD).variation.L
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "hr" => G34ActualPins.slitComparison.radius_eq
local notation "href" => G34ActualPins.slitComparison.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (SD).reference) j)

namespace R1SignTestChecks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The chained transport (column law, compact-lift readout, the inverse in `hperiod`, the
contragredient of `b2b_dualLocalSystem` through `hdual`) of the actual reference VHS along a based
meridian is `x ↦ x + (−6) • N_j x` in the Appendix A marking: the antecedent form that
`hframe_compat_scalarExtension` takes in `Assembly.Top`, with the same sign.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source);
`DualTransportChecks.dual_transport_eq_characterTransport`, `g34_phi_powered_braid_compact`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem chained_transport_eq_top_convention
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin)
        (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor SD hr href lift).val (atAnchor SD hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (j : Fin 17) (x : (L).fiber ref) :
    appendixPin.marking (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x) =
      appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) (appendixPin.marking x) := by
  obtain ⟨lift⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep Cover hCover j
  obtain ⟨winding, hWinding⟩ := MarkedReferenceBraidReadout.marked_plumbing_twist_winding
  have hmon : boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x =
      (g34_phi_actual_reference_dual slitPin).symm ((b2b_dualLocalSystem H).transport
        (FundamentalGroup.toPath (FundamentalGroup.fromPath (loop(j))))
          ((g34_phi_actual_reference_dual slitPin) x)) :=
    (g34_phi_actual_reference_dual slitPin).eq_symm_apply.mpr (hdual j x)
  rw [hmon, DualTransportChecks.dual_transport_eq_characterTransport j lift (hperiod j lift) x]
  let cmp := (SD).compare ref (SD).reference_pos
  let T := G34CurvePeriodMarkPin.characterTransport
    ((curvePin).mark (atAnchor SD hr href lift).val (atAnchor SD hr href lift).property)
  let coord := appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison
  change coord (cmp (cmp.symm (T (cmp x)))) = coord (cmp x) +
    ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
      Matrix.toLin' (g34b_N j) (coord (cmp x))
  have hbraid : coord (T (cmp x)) =
      Matrix.toLin' (g34_phi_powered_braid winding
        (markedPhiReferenceTorusBraid (fun _ ↦ (SD).reference) markedRootPlumbingExponent false
          (FundamentalGroup.fromPath (loop(j))))⁻¹) (coord (cmp x)) :=
    g34_phi_powered_braid_compact slitPin curvePin appendixPin winding hWinding j lift (cmp x)
  rw [show cmp (cmp.symm (T (cmp x))) = T (cmp x) from cmp.apply_symm_apply _, hbraid, g34_phi_powered_braid_local slitPin winding hWinding j,
    Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Int.cast_neg, Int.cast_natCast]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The decisive computation at Appendix `j = 6` (Lean index 5): with the premises of
`chained_transport_eq_top_convention`, the chained transport moves `b₇` by `−12 b₃` in the
Appendix A marking, which is `x − 6 • N₅ x`.
Assumes `hdual` and `hperiod`; it is not an independent test of either.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A, block `X₆` (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem chained_transport_sixth_entry
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin)
        (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor SD hr href lift).val (atAnchor SD hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) :
    let x := appendixPin.marking.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2))
    (appendixPin.marking (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) 5 x)
      (Sum.inl 2)).re = -12 := by
  intro x
  rw [chained_transport_eq_top_convention appendixPin hdual hperiod 5 x,
    LinearEquiv.apply_symm_apply]
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  change ((Pi.single (Sum.inr 2) (1 : ParabolicK) : (Fin 4 ⊕ Fin 4) → ParabolicK) (Sum.inl 2) +
    ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) *
      g34b_N 5 (Sum.inl 2) (Sum.inr 2)).re = -12
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Falsifier: under the same premises the opposite convention `x ↦ x + 6 • N₅ x` fails for the
sixth meridian (it would put `+12` where the chain computes `−12`).
Assumes `hdual` and `hperiod`; it is not an independent test of either.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A, block `X₆` (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem chained_transport_opposite_sign_fails
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin)
        (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor SD hr href lift).val (atAnchor SD hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) :
    ¬ ∀ x, appendixPin.marking (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) 5 x) =
      appendixPin.marking x + (markedRootPlumbingCenterOrder : ParabolicK) •
        Matrix.toLin' (g34b_N 5) (appendixPin.marking x) := by
  intro hopp
  let x := appendixPin.marking.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2))
  have h := chained_transport_sixth_entry appendixPin hdual hperiod
  change (appendixPin.marking (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) 5 x)
    (Sum.inl 2)).re = -12 at h
  rw [hopp x, LinearEquiv.apply_symm_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one] at h
  have hval : ((Pi.single (Sum.inr 2) (1 : ParabolicK) : (Fin 4 ⊕ Fin 4) → ParabolicK) (Sum.inl 2) +
      (markedRootPlumbingCenterOrder : ParabolicK) * g34b_N 5 (Sum.inl 2) (Sum.inr 2)).re ≠ -12 := by
    decide +kernel
  exact hval h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- `chained_transport_sixth_entry` at the actual Appendix A cell pin
`G34ActualAppendixPin.appendixCells`, whose `compactColumns` field is the computed column law
(`compactColumns_chosen`, from `compact_lift_column_in_selected_frame`).
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A, block `X₆` (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
Assumes `hdual` and `hperiod`; it is not an independent falsifier for either row. -/
theorem chained_transport_sixth_entry_at_appendixCells
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin)
        (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor SD hr href lift).val (atAnchor SD hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) :
    let x := G34ActualAppendixPin.appendixCells.marking.symm
      (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2))
    (G34ActualAppendixPin.appendixCells.marking
      (boundary_monodromy (SD).variation (fun _ ↦ (SD).reference) 5 x) (Sum.inl 2)).re = -12 :=
  chained_transport_sixth_entry G34ActualAppendixPin.appendixCells hdual hperiod

end R1SignTestChecks

#print axioms R1SignTestChecks.chained_transport_sixth_entry_at_appendixCells
#print axioms R1SignTestChecks.ambient_inverse_transport_eq_inverse_lift
#print axioms R1SignTestChecks.ambient_dual_transport_eq_pullback_inverse_lift
#print axioms R1SignTestChecks.inverseOnCover_periodMark
#print axioms R1SignTestChecks.anchor_periodMark_eq_inverse_lift
#print axioms R1SignTestChecks.sixth_signed_entry
#print axioms R1SignTestChecks.sixth_opposite_sign_entry
#print axioms R1SignTestChecks.sixth_lift_column_entry
#print axioms R1SignTestChecks.chained_transport_eq_top_convention
#print axioms R1SignTestChecks.chained_transport_sixth_entry
#print axioms R1SignTestChecks.chained_transport_opposite_sign_fails

end HodgeLean.Foundations.Program.G34Native
