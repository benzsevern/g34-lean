module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
public import HodgeLean.Foundations.Program.G34Native.MarkedE4InverseTransportBridge
import all HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap

/-! # U0 step P5: base point and casts for the `hperiod` binder

The `hperiod` binder of `g34_actual_theoremA_of_premises` reads

`curvePin.mark (atAnchor D hr href lift).val _ (m l) = m ((H.transport loop_j).symm l)`

with `D = rootData slitPin.data`, `m = g34_phi_actual_reference_lattice_mark slitPin` and
`loop_j` the meridian at `boundaryAnchor D`. Three casts stand between this and the ambient
law of step P2 (`g34_e4_fullBase_period_inverse_transport_eq_compactLift`, stated at
`referenceParameter` on `centreCover referenceParameter`):

* `m` is `actualPeriodMark ref hb` moved along `hindex : select (point ref hb) = index D`
  (`referenceLatticeMark_apply` puts that cast on the outside as `latticeCast`);
* `atAnchor` is the inverse compact lift moved along `hc : Dref = cover (index D)`
  (`atAnchor_eq_inverseOnCover`, and `hperiod_lhs_eq` moves it, with the `hindex` cast, to the
  outside, leaving the inverse lift on the selected cover `cover (select (point ref hb))`);
* `loop_j` at `boundaryAnchor D` is `loopAt j` at `referenceParameter` once
  `D.reference = markedRootPlumbingReference` (`loop_heq`, `transport_loop_symm_fiberCast`);
  at the actual pin this reference equation holds (`actual_reference_eq`).

The `fullBaseIndex_eq_slit ▸` of `slitAmbientMark` moves past `retainedCoverPeriodMark` in
`slitAmbientMark_periodMark_symm`, and the `hc ▸` of `atAnchor` moves past it in
`atAnchor_periodMark_coverCast`. With these, the ambient inverse transport at `ref`, read through
`slitAmbientMark`, is the period mark of the inverse lift on the selected cover
(`slitAmbient_inverse_loop_transport`, from P2); `selected_hy` turns P3's law into P4's premise;
`hperiod_of_selected` reduces the binder to the selected-cover form that P4
(`actualPeriodMark_factorMark`) gives; and `actual_hperiod_of_laws` states the binder at the chosen
pins from the P3 and P4 laws.

Every cast lemma follows by `subst` on an equation of cover indices, covers or reference points,
never by `rfl` across `b2b_vhs` or `b2b_dualLocalSystem` transports.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.HperiodBasePoint

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods fullBaseIndex_eq_slit)
open MarkedPrintedUnitSlit (point select)
open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferencePrymMotion (factorMark)

local notation "PrintedCover" => markedPrintedGeometricPrymFamily.cover
local notation "PrintedFactor" => markedPrintedGeometricPrymFamily.factor
local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "ActualAmbient" => fullBasePeriods hcoverActual hmonoActual walksActual
local notation "CompactFamily" =>
  MarkedCompactTotal.printedCommonWindowFamily hcoverActual hmonoActual
local notation "hCompact" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "Dref" => centreCover referenceParameter
local notation "PlumbingData" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "ReflectionCover" => GaloisCurveCover PrintedReflectionGroup 20
set_option hygiene false in
local notation "SD" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "anchorRef" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
local notation "meridianAt(" z ", " j ")" =>
  Path.Homotopic.Quotient.mk (boundary_loop (fun _ : Fin 17 ↦ z) j)

/-! ## Generic casts -/

/-- Identify the factor lattices of two equal printed cover indices.
Source: `Eq.rec` on `PrintedCoverIndex`. -/
def latticeCast {a b : PrintedCoverIndex} (h : a = b) :
    (PrintedFactor a).lattice (PrintedCover a) ≃+ (PrintedFactor b).lattice (PrintedCover b) :=
  h ▸ AddEquiv.refl _

/-- Identify the period lattices of two equal covers.
Source: `Eq.rec` on `GaloisCurveCover`. -/
def coverCast {C C' : ReflectionCover} (h : C = C') :
    b3_periodLattice ℂ C.C ≃ₗ[ℤ] b3_periodLattice ℂ C'.C :=
  h ▸ LinearEquiv.refl ℤ _

/-- Identify the fibres of a lattice local system at two equal points.
Source: `Eq.rec` on `boundary_punctured 17`. -/
def fiberCast (Hs : b2_LatticeLocalSystem (boundary_punctured 17)) {b c : boundary_punctured 17}
    (h : b = c) : Hs.fiber b ≃+ Hs.fiber c :=
  h ▸ AddEquiv.refl _

/-- The inverse of a deck-equivariant self-homeomorphism, moved along an equality of covers.
This is the shape of `MarkedReferenceMeridianGeometry.atAnchor`.
Source: `MarkedReferenceMeridianGeometry.atAnchor`. -/
def inverseOnCover {C C' : ReflectionCover} (hc : C = C') (e : C.C ≃ₜ C.C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    {m : C'.C ≃ₜ C'.C // ∀ (g : PrintedReflectionGroup) x, m (g • x) = g • m x} := by
  have hinv (g : PrintedReflectionGroup) (x : C.C) :
      e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  exact hc ▸ ⟨e.symm, hinv⟩

set_option maxHeartbeats 400000 in
/-- A lattice mark moved along an index equation is the mark followed by `latticeCast`.
Source: `Eq.rec` on `PrintedCoverIndex`. -/
theorem eqRec_mark_apply {T : Type} [AddCommGroup T] {a b : PrintedCoverIndex} (h : a = b)
    (m : T ≃+ (PrintedFactor a).lattice (PrintedCover a)) (l : T) :
    (h ▸ m : T ≃+ (PrintedFactor b).lattice (PrintedCover b)) l = latticeCast h (m l) := by
  subst h
  rfl

set_option maxHeartbeats 400000 in
/-- The underlying period of a moved lattice element is the moved period.
Source: `Eq.rec` on `PrintedCoverIndex`. -/
theorem latticeCast_val {a b : PrintedCoverIndex} (h : a = b)
    (y : (PrintedFactor a).lattice (PrintedCover a)) :
    ((latticeCast h y : (PrintedFactor b).lattice (PrintedCover b)) :
        b3_periodLattice ℂ (PrintedCover b).C) =
      coverCast (congrArg (fun k ↦ PrintedCover k) h) (y : b3_periodLattice ℂ (PrintedCover a).C) := by
  subst h
  rfl

set_option maxHeartbeats 400000 in
/-- The factor mark of a moved inverse lift commutes with `latticeCast`: both casts of the
`hperiod` left side go to the outside.
Source: `Eq.rec` on `PrintedCoverIndex` and `MarkedReferencePrymMotion.factorMark`. -/
theorem factorMark_inverseOnCover_latticeCast {C : ReflectionCover} {a b : PrintedCoverIndex}
    (h : a = b) (hca : C = PrintedCover a) (hcb : C = PrintedCover b) (e : C.C ≃ₜ C.C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (y : (PrintedFactor a).lattice (PrintedCover a)) :
    factorMark (inverseOnCover hcb e he).val (inverseOnCover hcb e he).property (latticeCast h y) =
      latticeCast h
        (factorMark (inverseOnCover hca e he).val (inverseOnCover hca e he).property y) := by
  subst h
  rfl

set_option maxHeartbeats 400000 in
/-- Moving the identity along an index equation intertwines the period mark of an inverse with
the period mark of the moved inverse.
Source: `Eq.rec` on `PrintedCoverIndex` and `retainedCoverPeriodMark`. -/
theorem eqRec_refl_periodMark_symm {a a' : PrintedCoverIndex} (h : a = a')
    (hc : PrintedCover a = PrintedCover a') (e : (PrintedCover a).C ≃ₜ (PrintedCover a).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (x : b3_periodLattice ℂ (PrintedCover a).C) :
    (h ▸ (LinearEquiv.refl ℤ (b3_periodLattice ℂ (PrintedCover a).C)) :
        b3_periodLattice ℂ (PrintedCover a).C ≃ₗ[ℤ] b3_periodLattice ℂ (PrintedCover a').C)
        (retainedCoverPeriodMark (C := PrintedCover a) (D := PrintedCover a) e.symm x) =
      retainedCoverPeriodMark (C := PrintedCover a') (D := PrintedCover a')
        (inverseOnCover hc e he).val
        ((h ▸ (LinearEquiv.refl ℤ (b3_periodLattice ℂ (PrintedCover a).C)) :
          b3_periodLattice ℂ (PrintedCover a).C ≃ₗ[ℤ] b3_periodLattice ℂ (PrintedCover a').C) x) := by
  subst h
  rfl

/-! ## Base point -/

/-- The boundary anchor of a reference point equal to the root plumbing reference is the
reference parameter.
Source: `boundaryAnchor` and `MarkedFullBaseGlobalSheet.referenceParameter`. -/
theorem anchor_eq_of_reference {z : UpperHalfPlane} (hz : z = markedRootPlumbingReference) :
    boundary_cover 17 (fun _ ↦ z) = referenceParameter := by
  subst hz
  rfl

set_option maxHeartbeats 400000 in
/-- The meridian at the boundary anchor is the meridian `loopAt j` at the reference parameter,
as a heterogeneous equality of path classes.
Source: `boundary_loop` and `anchor_eq_of_reference`. -/
theorem loop_heq {z : UpperHalfPlane} (hz : z = markedRootPlumbingReference) (j : Fin 17) :
    HEq (meridianAt(z, j)) (meridianAt(markedRootPlumbingReference, j)) := by
  subst hz
  rfl

set_option maxHeartbeats 400000 in
/-- The inverse transport along the meridian at the boundary anchor, read at the reference
parameter through the fibre identification, is the inverse transport along `loopAt j`.
Source: `loop_heq` and `b2_LatticeLocalSystem.transport`. -/
theorem transport_loop_symm_fiberCast (Hs : b2_LatticeLocalSystem (boundary_punctured 17))
    {z : UpperHalfPlane} (hz : z = markedRootPlumbingReference) (j : Fin 17)
    (x : Hs.fiber (boundary_cover 17 (fun _ ↦ z))) :
    fiberCast Hs (anchor_eq_of_reference hz)
        ((Hs.transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (meridianAt(z, j))))).symm x) =
      (Hs.transport (meridianAt(markedRootPlumbingReference, j))).symm
        (fiberCast Hs (anchor_eq_of_reference hz) x) := by
  subst hz
  rfl

/-- The reference centre cover is the printed cover selected at a positive-slit point equal to
the reference parameter.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`. -/
theorem selectedCover_eq (b : boundary_punctured 17) (href : b = referenceParameter)
    (hb : ∀ j, 0 < (b.val j).re) : Dref = PrintedCover (select (point b hb)) :=
  (congrArg centreCover href).symm.trans (congrArg (fun k ↦ PrintedCover k) (fullBaseIndex_eq_slit b hb))

/-- The reference centre cover is the cover at the index of the boundary anchor; this is the
equation `hc` inside `atAnchor`.
Source: `MarkedReferencePrymEndpoint.centre_eq`. -/
theorem anchorCover_eq (D : PlumbingData) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) : Dref = PrintedCover (index D) :=
  href ▸ MarkedReferencePrymEndpoint.centre_eq D hr

set_option maxHeartbeats 400000 in
/-- The anchor reading of a compact lift is the inverse lift moved along `anchorCover_eq`.
Source: the definition of `MarkedReferenceMeridianGeometry.atAnchor`. -/
theorem atAnchor_eq_inverseOnCover (D : PlumbingData) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    {F : TopologicalCoverFamily centreCover} {hF : IsCoveringMap (puncturedConfigurationMap F)}
    {j : Fin 17} (E : CompactLift F hF j) :
    atAnchor D hr href E = inverseOnCover (anchorCover_eq D hr href) E.val E.property.2.2 := by
  unfold MarkedReferenceMeridianGeometry.atAnchor inverseOnCover
  rfl

set_option maxHeartbeats 400000 in
/-- The `fullBaseIndex_eq_slit ▸` cast of `slitAmbientMark`, moved past the period mark of an
inverse: reading the inverse period mark of `e` on the reference centre cover at a boundary
anchor with reference `markedRootPlumbingReference`, through `slitAmbientMark`, is the period mark
of the inverse of `e` moved to the selected printed cover. The fibre identification
`fiberCast` carries the anchor to `referenceParameter`.
Source: the definition of `MarkedFullBasePrymTransport.slitAmbientMark` and
`eqRec_refl_periodMark_symm`. -/
theorem slitAmbientMark_periodMark_symm {z : UpperHalfPlane}
    (hz : z = markedRootPlumbingReference)
    (hb : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ z)).val j).re)
    (e : (Dref).C ≃ₜ (Dref).C) (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (x : (ActualAmbient).fiber (boundary_cover 17 (fun _ ↦ z))) :
    MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual _ hb
        ((fiberCast (ActualAmbient) (anchor_eq_of_reference hz)).symm
          (retainedCoverPeriodMark (C := Dref) (D := Dref) e.symm
            (fiberCast (ActualAmbient) (anchor_eq_of_reference hz) x))) =
      retainedCoverPeriodMark
        (inverseOnCover (selectedCover_eq _ (anchor_eq_of_reference hz) hb) e he).val
        (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual _ hb x) := by
  subst hz
  exact eqRec_refl_periodMark_symm (fullBaseIndex_eq_slit _ hb) _ e he x

set_option maxHeartbeats 400000 in
/-- The period mark of a moved inverse lift commutes with `coverCast` along an index equation.
Source: `Eq.rec` on `PrintedCoverIndex` and `retainedCoverPeriodMark`. -/
theorem inverseOnCover_periodMark_coverCast {C : ReflectionCover} {a b : PrintedCoverIndex}
    (h : a = b) (hca : C = PrintedCover a) (hcb : C = PrintedCover b) (e : C.C ≃ₜ C.C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (y : b3_periodLattice ℂ (PrintedCover a).C) :
    retainedCoverPeriodMark (C := PrintedCover b) (D := PrintedCover b)
        (inverseOnCover hcb e he).val (coverCast (congrArg (fun k ↦ PrintedCover k) h) y) =
      coverCast (congrArg (fun k ↦ PrintedCover k) h)
        (retainedCoverPeriodMark (C := PrintedCover a) (D := PrintedCover a)
          (inverseOnCover hca e he).val y) := by
  subst h
  rfl

set_option maxHeartbeats 400000 in
/-- The `hc ▸` cast of `atAnchor`, moved to the outside on periods: the period mark of the
anchor reading on the cover at `index D` is the period mark of the inverse lift on a cover at an
index `a` equal to `index D`, conjugated by `coverCast`.
Source: `atAnchor_eq_inverseOnCover` and `inverseOnCover_periodMark_coverCast`. -/
theorem atAnchor_periodMark_coverCast (D : PlumbingData) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    {F : TopologicalCoverFamily centreCover} {hF : IsCoveringMap (puncturedConfigurationMap F)}
    {j : Fin 17} (E : CompactLift F hF j) {a : PrintedCoverIndex} (h : a = index D)
    (hsel : Dref = PrintedCover a) (y : b3_periodLattice ℂ (PrintedCover a).C) :
    retainedCoverPeriodMark (C := PrintedCover (index D)) (D := PrintedCover (index D))
        (atAnchor D hr href E).val (coverCast (congrArg (fun k ↦ PrintedCover k) h) y) =
      coverCast (congrArg (fun k ↦ PrintedCover k) h)
        (retainedCoverPeriodMark (C := PrintedCover a) (D := PrintedCover a)
          (inverseOnCover hsel E.val E.property.2.2).val y) := by
  have hA := atAnchor_eq_inverseOnCover D hr href E
  refine (congrArg (fun A : {e : (PrintedCover (index D)).C ≃ₜ (PrintedCover (index D)).C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x} ↦
        retainedCoverPeriodMark (C := PrintedCover (index D)) (D := PrintedCover (index D)) A.val
          (coverCast (congrArg (fun k ↦ PrintedCover k) h) y)) hA).trans ?_
  exact inverseOnCover_periodMark_coverCast h hsel (anchorCover_eq D hr href) E.val E.property.2.2 y

set_option maxHeartbeats 400000 in
/-- The ambient inverse transport along the meridian at a boundary anchor with reference
`markedRootPlumbingReference`, read on the selected printed cover through `slitAmbientMark`, is
the period mark of the inverse compact lift moved to that cover.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 (checked against source);
`g34_e4_fullBase_period_inverse_transport_eq_compactLift` (U0 step P2) and
`eqRec_refl_periodMark_symm`. -/
theorem slitAmbient_inverse_loop_transport {z : UpperHalfPlane}
    (hz : z = markedRootPlumbingReference)
    (hb : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ z)).val j).re) (j : Fin 17)
    (E : CompactLift CompactFamily hCompact j)
    (x : (ActualAmbient).fiber (boundary_cover 17 (fun _ ↦ z))) :
    MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual _ hb
        (((ActualAmbient).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (meridianAt(z, j))))).symm x) =
      retainedCoverPeriodMark
        (inverseOnCover (selectedCover_eq _ (anchor_eq_of_reference hz) hb) E.val
          E.property.2.2).val
        (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual _ hb x) := by
  let moveFibre := fiberCast (ActualAmbient) (anchor_eq_of_reference hz)
  let ambient := MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual _ hb
  -- base point: the meridian at the anchor is `loopAt j` at the reference parameter
  have hloop : moveFibre (((ActualAmbient).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (meridianAt(z, j))))).symm x) =
      ((ActualAmbient).transport (meridianAt(markedRootPlumbingReference, j))).symm (moveFibre x) :=
    transport_loop_symm_fiberCast (ActualAmbient) hz j x
  -- step P2 at the reference parameter
  have hP2 : ((ActualAmbient).transport (meridianAt(markedRootPlumbingReference, j))).symm (moveFibre x) =
      retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm (moveFibre x) :=
    g34_e4_fullBase_period_inverse_transport_eq_compactLift hcoverActual hmonoActual walksActual
      hCompact j E (moveFibre x)
  have hback : ((ActualAmbient).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (meridianAt(z, j))))).symm x =
      moveFibre.symm (retainedCoverPeriodMark (C := Dref) (D := Dref) E.val.symm (moveFibre x)) :=
    (moveFibre.eq_symm_apply).mpr (hloop.trans hP2)
  exact (congrArg ambient hback).trans
    (slitAmbientMark_periodMark_symm hz hb E.val E.property.2.2 x)

/-! ## The slit pin -/

variable (slitPin : G34SlitComparisonPin)

/-- The selector index equation `hindex` inside `g34_phi_actual_reference_lattice_mark`.
Source: `G34SlitComparisonPin.radius_eq` and `MarkedReferencePrymEndpoint.index`. -/
theorem referenceIndex_eq :
    select (point anchorRef (SD).reference_pos) = index (SD) := by
  apply congrArg (markedRootPlumbingSelector markedRootPlumbingExponent)
  apply Subtype.ext
  exact congrArg (fun r : ℝ ↦ fun j ↦ (r : ℂ) * (anchorRef).val j) slitPin.radius_eq.symm

set_option maxHeartbeats 400000 in
/-- The reference lattice mark is the actual period mark followed by `latticeCast` along the
selector index equation: the `hindex ▸` of `m`, on the outside.
Source: the definition of `g34_phi_actual_reference_lattice_mark` and `eqRec_mark_apply`. -/
theorem referenceLatticeMark_apply (l : (ActualPeriods).fiber anchorRef) :
    g34_phi_actual_reference_lattice_mark slitPin l =
      latticeCast (referenceIndex_eq slitPin)
        (MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos l) := by
  unfold g34_phi_actual_reference_lattice_mark
  exact eqRec_mark_apply _ _ l

set_option maxHeartbeats 400000 in
/-- The left side of `hperiod` at the factor marks: the `hc ▸` of `atAnchor` and the `hindex ▸`
of `m` both go to the outside, leaving the factor mark of the inverse lift on the selected cover
applied to the actual period mark.
Source: `atAnchor_eq_inverseOnCover`, `referenceLatticeMark_apply` and
`factorMark_inverseOnCover_latticeCast`. -/
theorem hperiod_lhs_eq {j : Fin 17} (E : CompactLift CompactFamily hCompact j)
    (l : (ActualPeriods).fiber anchorRef) :
    factorMark (atAnchor (SD) slitPin.radius_eq slitPin.anchor_eq E).val
        (atAnchor (SD) slitPin.radius_eq slitPin.anchor_eq E).property
        (g34_phi_actual_reference_lattice_mark slitPin l) =
      latticeCast (referenceIndex_eq slitPin)
        (factorMark
          (inverseOnCover (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos) E.val
            E.property.2.2).val
          (inverseOnCover (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos) E.val
            E.property.2.2).property
          (MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos l)) := by
  have hA := atAnchor_eq_inverseOnCover (SD) slitPin.radius_eq slitPin.anchor_eq E
  have hm := referenceLatticeMark_apply slitPin l
  have hcast := factorMark_inverseOnCover_latticeCast (referenceIndex_eq slitPin)
    (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos)
    (anchorCover_eq (SD) slitPin.radius_eq slitPin.anchor_eq) E.val E.property.2.2
    (MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos l)
  refine (congrArg (fun A : {e : (PrintedCover (index (SD))).C ≃ₜ (PrintedCover (index (SD))).C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x} ↦
        factorMark A.val A.property (g34_phi_actual_reference_lattice_mark slitPin l)) hA).trans ?_
  refine (congrArg (factorMark
    (inverseOnCover (anchorCover_eq (SD) slitPin.radius_eq slitPin.anchor_eq) E.val
      E.property.2.2).val
    (inverseOnCover (anchorCover_eq (SD) slitPin.radius_eq slitPin.anchor_eq) E.val
      E.property.2.2).property) hm).trans ?_
  exact hcast

set_option maxHeartbeats 400000 in
/-- The right side of `hperiod`: the `hindex ▸` of `m` on the outside.
Source: `referenceLatticeMark_apply`. -/
theorem hperiod_rhs_eq (j : Fin 17) (l : (ActualPeriods).fiber anchorRef) :
    g34_phi_actual_reference_lattice_mark slitPin
        (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (meridianAt((SD).reference, j))))).symm l) =
      latticeCast (referenceIndex_eq slitPin)
        (MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos
          (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
            (meridianAt((SD).reference, j))))).symm l)) :=
  referenceLatticeMark_apply slitPin _

set_option maxHeartbeats 400000 in
/-- Implication from the selected-cover form: if the factor mark of the inverse lift on the
selected cover carries the actual period mark of `l` to the actual period mark of the inverse
transport of `l`, then the `hperiod` binder holds at the factor marks.
Source: `hperiod_lhs_eq` and `hperiod_rhs_eq`. -/
theorem hperiod_of_selected
    (hselected : ∀ (j : Fin 17) (E : CompactLift CompactFamily hCompact j)
      (l : (ActualPeriods).fiber anchorRef),
      factorMark
          (inverseOnCover (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos) E.val
            E.property.2.2).val
          (inverseOnCover (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos) E.val
            E.property.2.2).property
          (MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos l) =
        MarkedActualRationalComparison.actualPeriodMark anchorRef (SD).reference_pos
          (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
            (meridianAt((SD).reference, j))))).symm l))
    (j : Fin 17) (E : CompactLift CompactFamily hCompact j) (l : (ActualPeriods).fiber anchorRef) :
    factorMark (atAnchor (SD) slitPin.radius_eq slitPin.anchor_eq E).val
        (atAnchor (SD) slitPin.radius_eq slitPin.anchor_eq E).property
        (g34_phi_actual_reference_lattice_mark slitPin l) =
      g34_phi_actual_reference_lattice_mark slitPin
        (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (meridianAt((SD).reference, j))))).symm l) :=
  (hperiod_lhs_eq slitPin E l).trans
    ((congrArg (latticeCast (referenceIndex_eq slitPin)) (hselected j E l)).trans
      (hperiod_rhs_eq slitPin j l).symm)

set_option maxHeartbeats 400000 in
/-- Implication from the saturated transport law (the shape of U0 step P3,
`MarkedFullBasePrymTransport.saturationMark_transport`): when the reference is the root
plumbing reference, the slit ambient image of the saturated mark of the inverse transport of `l`
along the meridian is the period mark of the inverse lift on the selected cover applied to that
of `l`. This is the premise `hy` of step P4 (`actualPeriodMark_factorMark`) at
`b = boundaryAnchor D`, `y = l`, `y' = (H.transport loop_j).symm l`.
Source: `slitAmbient_inverse_loop_transport` (from U0 step P2) and the law `hP3`. -/
theorem selected_hy (hz : (SD).reference = markedRootPlumbingReference)
    (hP3 : ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
      (x : (ActualPeriods).fiber b),
      (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual c
          ((ActualPeriods).transport path x) : (ActualAmbient).fiber c) =
        (ActualAmbient).transport path
          (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b x :
            (ActualAmbient).fiber b))
    (j : Fin 17) (E : CompactLift CompactFamily hCompact j) (l : (ActualPeriods).fiber anchorRef) :
    MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual anchorRef
        (SD).reference_pos
        (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual anchorRef
          (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
            (meridianAt((SD).reference, j))))).symm l) : (ActualAmbient).fiber anchorRef) =
      retainedCoverPeriodMark (C := PrintedCover (select (point anchorRef (SD).reference_pos)))
        (D := PrintedCover (select (point anchorRef (SD).reference_pos)))
        (inverseOnCover (selectedCover_eq _ slitPin.anchor_eq (SD).reference_pos) E.val
          E.property.2.2).val
        (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual anchorRef
          (SD).reference_pos
          (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual anchorRef
            l : (ActualAmbient).fiber anchorRef)) := by
  let γ : Path.Homotopic.Quotient anchorRef anchorRef :=
    FundamentalGroup.toPath (FundamentalGroup.fromPath (meridianAt((SD).reference, j)))
  let sat := MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual anchorRef
  have hback : (ActualPeriods).transport γ (((ActualPeriods).transport γ).symm l) = l :=
    ((ActualPeriods).transport γ).apply_symm_apply l
  have hlaw : (sat l : (ActualAmbient).fiber anchorRef) =
      (ActualAmbient).transport γ (sat (((ActualPeriods).transport γ).symm l) :
        (ActualAmbient).fiber anchorRef) :=
    (congrArg (fun y ↦ (sat y : (ActualAmbient).fiber anchorRef)) hback).symm.trans
      (hP3 γ (((ActualPeriods).transport γ).symm l))
  have hsat : (sat (((ActualPeriods).transport γ).symm l) : (ActualAmbient).fiber anchorRef) =
      ((ActualAmbient).transport γ).symm (sat l : (ActualAmbient).fiber anchorRef) :=
    (((ActualAmbient).transport γ).symm_apply_eq).mpr hlaw |>.symm
  exact (congrArg (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual
      anchorRef (SD).reference_pos) hsat).trans
    (slitAmbient_inverse_loop_transport hz (SD).reference_pos j E (sat l))

/-! ## The actual pin -/

/-- At the chosen slit pin the reference point is the root plumbing reference `i`.
Source: the conjunct `D.reference = markedRootPlumbingReference` of the existential that
`MarkedFullBasePrymTransport.integralData` is chosen from (as in
`MarkedPhiPoweredTransportSplit.integralData_anchor`). -/
theorem actual_reference_eq :
    (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).reference =
      markedRootPlumbingReference :=
  ((MarkedFullBasePrymTransport.integralAssembly hcoverActual hmonoActual walksActual
    actual_t1_polarized_family).choose_spec.2
      (MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration hcoverActual
        hmonoActual walksActual actual_t1_polarized_family)
      actual_t1_integralData_hQ_actual).choose_spec.2.1

set_option maxHeartbeats 400000 in
/-- Implication from the saturated transport law (shape of U0 step P3) and the naturality of the
actual period mark (shape of U0 step P4, `actualPeriodMark_factorMark`): the `hperiod` binder of
`g34_actual_theoremA_of_premises` holds at the chosen pins `G34ActualPins.slitComparison` and
`G34ActualPins.curvePeriodMarks`. Step P6 is this lemma applied to the P3 and P4 theorems.
Source: `hperiod_of_selected`, `selected_hy` and `actual_reference_eq`. -/
theorem actual_hperiod_of_laws
    (hP3 : ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
      (x : (ActualPeriods).fiber b),
      (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual c
          ((ActualPeriods).transport path x) : (ActualAmbient).fiber c) =
        (ActualAmbient).transport path
          (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b x :
            (ActualAmbient).fiber b))
    (hP4 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
      (e : (PrintedCover (select (point b hb))).C ≃ₜ (PrintedCover (select (point b hb))).C)
      (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
      (y y' : (ActualPeriods).fiber b),
      MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
          (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b y' :
            (ActualAmbient).fiber b) =
        retainedCoverPeriodMark (C := PrintedCover (select (point b hb)))
          (D := PrintedCover (select (point b hb))) e
          (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
            (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b y :
              (ActualAmbient).fiber b)) →
      factorMark e he (MarkedActualRationalComparison.actualPeriodMark b hb y) =
        MarkedActualRationalComparison.actualPeriodMark b hb y')
    (j : Fin 17) (lift : CompactLift CompactFamily hCompact j)
    (l : (ActualPeriods).fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data))) :
    G34ActualPins.curvePeriodMarks.mark
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)
          G34ActualPins.slitComparison.radius_eq G34ActualPins.slitComparison.anchor_eq lift).val
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)
          G34ActualPins.slitComparison.radius_eq G34ActualPins.slitComparison.anchor_eq lift).property
        (g34_phi_actual_reference_lattice_mark G34ActualPins.slitComparison l) =
      g34_phi_actual_reference_lattice_mark G34ActualPins.slitComparison
        (((ActualPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦
            (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).reference)
              j))))).symm l) :=
  hperiod_of_selected G34ActualPins.slitComparison
    (fun j E l ↦ hP4 _ _ _ _ l _
      (selected_hy G34ActualPins.slitComparison actual_reference_eq hP3 j E l)) j lift l

end HodgeLean.Foundations.Program.G34Native.HperiodBasePoint

#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.referenceLatticeMark_apply
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.hperiod_lhs_eq
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.hperiod_of_selected
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.transport_loop_symm_fiberCast
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.loop_heq
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.slitAmbient_inverse_loop_transport
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.actual_reference_eq
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.selected_hy
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.actual_hperiod_of_laws
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.slitAmbientMark_periodMark_symm
#print axioms HodgeLean.Foundations.Program.G34Native.HperiodBasePoint.atAnchor_periodMark_coverCast
