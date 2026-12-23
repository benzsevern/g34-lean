module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap

import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWinding

/-! Independent evaluation of the transport on the actual dual local system
`b2b_dualLocalSystem H` along the third based meridian, at the actual pins.
The evaluation goes through `b2b_dualTransport_apply` and the compact-lift period
comparison `hperiod`; it takes no `hdual` premise and does not use the period-map
assembly theorem. The second check shows that an identity (degenerate) transport is
incompatible with this evaluation, so it cannot satisfy the `hdual` contract.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "slitPin" => G34ActualPins.slitComparison
local notation "curvePin" => G34ActualPins.curvePeriodMarks
local notation "unitData" => G34ActualPins.slitComparison.data
local notation "D" => MarkedPhiPoweredTransportSplit.rootData unitData
local notation "ref" => boundaryAnchor D
set_option quotPrecheck false in
local notation "L" => (D).variation.L
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "hr" => G34ActualPins.slitComparison.radius_eq
local notation "href" => G34ActualPins.slitComparison.anchor_eq
local notation "Geo" => markedPrintedGeometricPrymFamily
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)

namespace DualTransportChecks

set_option maxHeartbeats 400000 in
/-- The transport of the actual dual local system along a based meridian, pulled back through
the actual reference dual, is the character transport along a compact lift of that meridian.
Uses only `b2b_dualTransport_apply`, the reference evaluation and the compact-lift period
comparison; no `hdual` premise.
Source: G34 v1.5, §8.1, Lemma 8.2 (checked against source); `b2b_dualTransport_apply`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem dual_transport_eq_characterTransport (j : Fin 17) (lift : CompactLift Cover hCover j)
    (hperiod : ∀ l,
      (curvePin).mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (x : (L).fiber ref) :
    (g34_phi_actual_reference_dual slitPin).symm
        ((b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
          (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x)) =
      ((D).compare ref (D).reference_pos).symm
        (G34CurvePeriodMarkPin.characterTransport
          ((curvePin).mark (atAnchor D hr href lift).val (atAnchor D hr href lift).property)
          ((D).compare ref (D).reference_pos x)) := by
  refine ((g34_phi_actual_reference_dual slitPin).symm_apply_eq).mpr ?_
  refine LinearMap.ext fun l ↦ ?_
  refine (LinearMap.congr_fun (b2b_dualTransport_apply H (FundamentalGroup.toPath
    (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x)) l).trans ?_
  change ((Geo).factor (index D)).h1 ((Geo).cover (index D))
      ((D).compare ref (D).reference_pos x)
      ((g34_phi_actual_reference_lattice_mark slitPin)
        (((H).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath (loop(j))))).symm l)) =
    ((Geo).factor (index D)).h1 ((Geo).cover (index D))
      ((D).compare ref (D).reference_pos (((D).compare ref (D).reference_pos).symm
        (G34CurvePeriodMarkPin.characterTransport
          ((curvePin).mark (atAnchor D hr href lift).val (atAnchor D hr href lift).property)
          ((D).compare ref (D).reference_pos x))))
      ((g34_phi_actual_reference_lattice_mark slitPin) l)
  refine (congrArg (((Geo).factor (index D)).h1 ((Geo).cover (index D))
    ((D).compare ref (D).reference_pos x)) (hperiod l)).symm.trans ?_
  refine (G34CurvePeriodMarkPin.characterTransport_apply
    ((curvePin).mark (atAnchor D hr href lift).val (atAnchor D hr href lift).property)
    ((D).compare ref (D).reference_pos x) ((g34_phi_actual_reference_lattice_mark slitPin) l)).symm.trans ?_
  exact congrArg (fun z ↦ ((Geo).factor (index D)).h1 ((Geo).cover (index D)) z
      ((g34_phi_actual_reference_lattice_mark slitPin) l))
    (LinearEquiv.apply_symm_apply ((D).compare ref (D).reference_pos) _).symm

end DualTransportChecks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Evaluation of the actual dual transport at the third meridian: pulled back through the
actual reference dual and read in the Appendix A marking, the transport of the dual of the
right second vector has left second coordinate minus eighteen. No `hdual` premise is taken;
the transport is evaluated by `b2b_dualTransport_apply` and the compact-lift comparison.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_actual_dual_transport_third_column
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) :
    let x := appendixPin.marking.symm (Pi.single (Sum.inr 1) 1)
    let y := (g34_phi_actual_reference_dual slitPin).symm
      ((b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(2)))) ((g34_phi_actual_reference_dual slitPin) x))
    (appendixPin.marking y (Sum.inl 1)).re = -18 := by
  obtain ⟨lift⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep Cover hCover 2
  obtain ⟨winding, hWinding⟩ := MarkedReferenceBraidReadout.marked_plumbing_twist_winding
  let v : (Fin 4 ⊕ Fin 4) → ParabolicK := Pi.single (Sum.inr 1) 1
  let x := appendixPin.marking.symm v
  change (appendixPin.marking ((g34_phi_actual_reference_dual slitPin).symm
    ((b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
      (FundamentalGroup.fromPath (loop(2)))) ((g34_phi_actual_reference_dual slitPin) x)))
        (Sum.inl 1)).re = _
  rw [DualTransportChecks.dual_transport_eq_characterTransport 2 lift (hperiod 2 lift) x]
  change ((appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison)
    ((D).compare ref (D).reference_pos (((D).compare ref (D).reference_pos).symm
      (G34CurvePeriodMarkPin.characterTransport
        ((curvePin).mark (atAnchor D hr href lift).val (atAnchor D hr href lift).property)
        ((D).compare ref (D).reference_pos x)))) (Sum.inl 1)).re = _
  have hcmp := congrArg (appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison)
    (LinearEquiv.apply_symm_apply ((D).compare ref (D).reference_pos)
      (G34CurvePeriodMarkPin.characterTransport
        ((curvePin).mark (atAnchor D hr href lift).val (atAnchor D hr href lift).property)
        ((D).compare ref (D).reference_pos x)))
  have hbraid := g34_phi_powered_braid_compact slitPin curvePin appendixPin winding hWinding 2 lift
    ((D).compare ref (D).reference_pos x)
  have hx : (appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison)
      ((D).compare ref (D).reference_pos x) = v :=
    appendixPin.marking.apply_symm_apply v
  have hall := hcmp.trans (hbraid.trans (congrArg₂ (fun (M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK)
      (w : (Fin 4 ⊕ Fin 4) → ParabolicK) ↦ Matrix.toLin' M w)
    (g34_phi_powered_braid_local slitPin winding hWinding 2) hx))
  refine (congrArg (fun w : (Fin 4 ⊕ Fin 4) → ParabolicK ↦ (w (Sum.inl 1)).re) hall).trans ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  change ((1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK) (Sum.inl 1) (Sum.inr 1) +
    (-(markedRootPlumbingCenterOrder : ParabolicK)) * g34b_N 2 (Sum.inl 1) (Sum.inr 1)).re = -18
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Falsifier for the `hdual` contract at the actual dual local system: the transport of
`b2b_dualLocalSystem H` along the third meridian is not the identity. A degenerate (identity)
transport would leave the dual of the right second vector fixed, whose left second coordinate
is zero, while the evaluation above gives minus eighteen.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_actual_dual_transport_identity_fails
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePin).mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property
          ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) :
    ¬ ∀ φ, (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(2)))) φ = φ := by
  intro hid
  have h := g34_phi_actual_dual_transport_third_column appendixPin hperiod
  let v : (Fin 4 ⊕ Fin 4) → ParabolicK := Pi.single (Sum.inr 1) 1
  let x := appendixPin.marking.symm v
  have e : (g34_phi_actual_reference_dual slitPin).symm
      ((b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(2)))) ((g34_phi_actual_reference_dual slitPin) x)) = x :=
    (congrArg (g34_phi_actual_reference_dual slitPin).symm (hid _)).trans
      ((g34_phi_actual_reference_dual slitPin).symm_apply_apply x)
  have key : (appendixPin.marking ((g34_phi_actual_reference_dual slitPin).symm
      ((b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(2)))) ((g34_phi_actual_reference_dual slitPin) x)))
        (Sum.inl 1)).re = (v (Sum.inl 1)).re :=
    congrArg (fun w : (Fin 4 ⊕ Fin 4) → ParabolicK ↦ (w (Sum.inl 1)).re)
      ((congrArg appendixPin.marking e).trans (appendixPin.marking.apply_symm_apply v))
  have h0 : (v (Sum.inl 1)).re ≠ -18 := by
    decide +kernel
  exact h0 (key.symm.trans h)

#print axioms DualTransportChecks.dual_transport_eq_characterTransport
#print axioms g34_phi_actual_dual_transport_third_column
#print axioms g34_phi_actual_dual_transport_identity_fails

end HodgeLean.Foundations.Program.G34Native
