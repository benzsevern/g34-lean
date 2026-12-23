module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
import HodgeLean.Foundations.Library.AlgebraicTopology.NonzeroWinding
import HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplitDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianSignedColumnChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks

/-! Applications of the braid readout at the two `hbraid` consumers: the binder of
main's meridian route (`MarkedReferenceMeridianGeometryChecks.lean:60`, the `hbraid`
argument next to `hlocal`) and the existential leaf of the C1 split
(`MarkedPhiPoweredTransportSplit.assemble`, binder `hbraidEx`, through the public
`marked_reference_cocycle_pullback_braid`). Statements 3 and 5 read coordinates in explicit
Appendix A cells `(A : AppendixCells) hv he ht`; the applications take these as binders or
obtain them from `appendix_cells_nonempty` and `appendix_cells_attachments`. The generic conjugation
example also transports the existence equation to the selected Appendix A frame:
the change of coordinates from `A.coordinatesOf` to `markedReferencePrymParabolicCoordinates`
conjugates `R`. Choice independence: the `-18` braid readout at the meridian `2` holds for every
explicit family, and one `R` serves every family (`appendix_cells_coordinates_unit`: the
coordinates of two families differ by a unit scalar, which commutes with every `1 - 6 N_j`).
Also the orientation check of the readout: on the turn
`j = 2` the cocycle value at the point-push preimage and at the image of the class `2`
differ by the `∓18` entry of `1 ∓ 6 N_2`, on every cocycle system and on the one of
`marked_reference_appendix_cocycles`; the transport side of the direction (the compact
lift acts through `atAnchor`, whose value is `L.val.symm`, and `transport` pulls
characters back along `factorMark`; `L.val` covers the sweep endpoint whose map on the
fibre group is `referenceMeridianEndpoint j`); and the rejection of `R := 1` in the
conclusion of `marked_reference_cocycle_pullback_braid`. The selected-frame identity
falsifier uses statement 11 and the independently evaluated signed entry.
Source: G34 v1.5, §8.1, Lemma 8.1 and Appendix A (checked against source). The lemma
identifies marked monodromy with braid pullback on parabolic cocycles, and Appendix A
provides the explicit twist matrices. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

open HodgeLean.Foundations.Program
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedReferencePrymEndpoint (boundaryAnchor comparison index MatchingMonodromy)
open MarkedReferenceAppendixCells (AppendixCells appendix_cells_nonempty
  appendix_cells_attachments appendix_cells_coordinates_unit)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor
  meridianParameters signedIntervalCocycleColumn point_push_meridian_parameters)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedReferencePrymMotion (transport)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint
  powered_meridian_endpoint_interval_word)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open scoped Matrix

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK

local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "coordinates" => markedReferencePrymRationalCoordinates
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "PrymRef" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)
set_option quotPrecheck false in
local notation "xcoords(" A ", " hv ", " he ", " ht ")" =>
  ((HodgeLean.Foundations.WeilHermitian.WithJ.equiv ⟨(PrymRef).W.J, (PrymRef).W.J_sq⟩).symm.trans
    ((AppendixCells.coordinatesOf A hv he ht).restrictScalars ℚ))
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
set_option quotPrecheck false in
local notation "FibreSpace" => (centreCover referenceParameter).puncturedBase
local notation "β(" D ")" =>
  (markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)
    markedRootPlumbingExponent false)
local notation "loop(" D ", " j ")" =>
  (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)))

-- Main's meridian route (L8b): the `hbraid` binder for a given `R` with the local values, with the
-- binders of `MarkedReferenceMeridianGeometryChecks.lean:50-58` copied and the coordinates read in
-- explicit Appendix A cells `A hv he ht` (statements 3 and 4 in coordinates `A.coordinatesOf`).
set_option maxHeartbeats 400000 in
example
    (D : Data) (h : MatchingMonodromy D) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hF : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (R : Braid →* Matrix I I ParabolicK)
    (hlocal : ∀ j, R (β(D) (loop(D, j)))⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∀ (j : Fin 17)
        (E : CompactLift (printedCommonWindowFamily hcover hmono) hF j) y,
      xcoords(A, hv, he, ht) (comparison D h (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R (β(D) (loop(D, j)))⁻¹) (xcoords(A, hv, he, ht) (comparison D h y)) := by
  obtain ⟨ρ, u, hu, hpush⟩ :=
    marked_reference_point_push_readout hcover hmono hF D h hr href A hv he ht
  exact marked_reference_braid_of_point_push_coordinates (A.coordinatesOf hv he ht) D h
    markedRootPlumbingExponent false R hr href (printedCommonWindowFamily hcover hmono) hF
    hlocal ρ u hu hpush

-- The same application with the explicit cells supplied by `appendix_cells_nonempty` and
-- `appendix_cells_attachments`: no cell binder remains.
set_option maxHeartbeats 400000 in
example
    (D : Data) (h : MatchingMonodromy D) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hF : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (R : Braid →* Matrix I I ParabolicK)
    (hlocal : ∀ j, R (β(D) (loop(D, j)))⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j) :
    ∃ (A : AppendixCells) (hv : Function.Injective A.cells.vert)
      (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells))
      (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri),
      ∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hF j) y,
        xcoords(A, hv, he, ht) (comparison D h (transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
          Matrix.toLin' (R (β(D) (loop(D, j)))⁻¹) (xcoords(A, hv, he, ht) (comparison D h y)) := by
  obtain ⟨A⟩ := appendix_cells_nonempty
  obtain ⟨hv, he, ht⟩ := appendix_cells_attachments A
  obtain ⟨ρ, u, hu, hpush⟩ :=
    marked_reference_point_push_readout hcover hmono hF D h hr href A hv he ht
  exact ⟨A, hv, he, ht, marked_reference_braid_of_point_push_coordinates (A.coordinatesOf hv he ht)
    D h markedRootPlumbingExponent false R hr href (printedCommonWindowFamily hcover hmono) hF
    hlocal ρ u hu hpush⟩

-- C1's split: the binder `hbraidEx` of `MarkedPhiPoweredTransportSplit.assemble` in the explicit
-- coordinates, at `rootData D`, as the public statement 5 gives it.
set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData D) = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    let D := MarkedPhiPoweredTransportSplit.rootData D
    let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
    let hr : D.radius = markedRootPlumbingRadius := hr
    let href := href
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ (j : Fin 17)
        (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      xcoords(A, hv, he, ht) (comparison D hm (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R (β (loop j))⁻¹) (xcoords(A, hv, he, ht) (comparison D hm y)) :=
  marked_reference_cocycle_pullback_braid (MarkedPhiPoweredTransportSplit.rootData D) hr href
    hcover hmono hP A hv he ht

/-- The inverse coordinate change composed with the change is the identity matrix.
Source: `LinearMap.toMatrix'_comp`, `LinearMap.toMatrix'_id`. -/
private theorem toMatrix'_symm_mul (M : (I → ParabolicK) ≃ₗ[ParabolicK] (I → ParabolicK)) :
    LinearMap.toMatrix' (M.symm : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) *
      LinearMap.toMatrix' (M : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) = 1 := by
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun x ↦ M.symm_apply_apply x

/-- The coordinate change composed with its inverse is the identity matrix.
Source: `LinearMap.toMatrix'_comp`, `LinearMap.toMatrix'_id`. -/
private theorem toMatrix'_mul_symm (M : (I → ParabolicK) ≃ₗ[ParabolicK] (I → ParabolicK)) :
    LinearMap.toMatrix' (M : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) *
      LinearMap.toMatrix' (M.symm : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) = 1 := by
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun x ↦ M.apply_symm_apply x

/-- Conjugation by `P` with left inverse `P'` is multiplicative.
Source: Mathlib, `Matrix.mul_assoc` and `Matrix.one_mul`. -/
private theorem conj_mul (P P' X Y : Matrix I I ParabolicK) (h : P' * P = 1) :
    P * (X * Y) * P' = P * X * P' * (P * Y * P') := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P' P, h, Matrix.one_mul]

/-- A matrix action conjugated by a coordinate change `M`: `g ↦ M R(g) M⁻¹`.
Source: `conj_mul`, `toMatrix'_symm_mul`, and `toMatrix'_mul_symm`. -/
private def conjAction (M : (I → ParabolicK) ≃ₗ[ParabolicK] (I → ParabolicK))
    (R : Braid →* Matrix I I ParabolicK) : Braid →* Matrix I I ParabolicK where
  toFun g := LinearMap.toMatrix' (M : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) * R g *
    LinearMap.toMatrix' (M.symm : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK))
  map_one' := by rw [map_one, mul_one, toMatrix'_mul_symm]
  map_mul' g g' := by
    rw [map_mul]
    exact conj_mul _ _ _ _ (toMatrix'_symm_mul M)

/-- An `hbraid` equation read in coordinates `c` gives one in coordinates `M ∘ c` for the
conjugated matrix. Source: `LinearMap.toMatrix'_mulVec`, `Matrix.mulVec_mulVec`. -/
private theorem hbraid_conj {W : Type*} (T : W → W) (c c' : W → I → ParabolicK)
    (M : (I → ParabolicK) ≃ₗ[ParabolicK] (I → ParabolicK)) (hM : ∀ x, c' x = M (c x))
    (B : Matrix I I ParabolicK) (hb : ∀ y, c (T y) = Matrix.toLin' B (c y)) (y : W) :
    c' (T y) = Matrix.toLin'
      (LinearMap.toMatrix' (M : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK)) * B *
        LinearMap.toMatrix' (M.symm : (I → ParabolicK) →ₗ[ParabolicK] (I → ParabolicK))) (c' y) := by
  have hy : c y = M.symm (c' y) := by rw [hM, LinearEquiv.symm_apply_apply]
  rw [hM (T y), hb, hy]
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe]

/-- Rational coordinates read through `Q'` are those read through `Q` followed by `Q⁻¹ Q'`.
Source: `LinearEquiv.symm_apply_apply`. -/
private theorem rational_change (Q Q' : HodgeLean.Foundations.WeilHermitian.WithJ (a := -3) (HQ (PrymRef).X 1)
      ⟨(PrymRef).W.J, (PrymRef).W.J_sq⟩ ≃ₗ[ParabolicK] (I → ParabolicK))
    (x : HQ (PrymRef).X 1) :
    ((HodgeLean.Foundations.WeilHermitian.WithJ.equiv ⟨(PrymRef).W.J, (PrymRef).W.J_sq⟩).symm.trans
      (Q'.restrictScalars ℚ)) x =
      (Q.symm.trans Q')
        (((HodgeLean.Foundations.WeilHermitian.WithJ.equiv ⟨(PrymRef).W.J, (PrymRef).W.J_sq⟩).symm.trans
          (Q.restrictScalars ℚ)) x) := by
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.symm_apply_apply]

-- (b') The binder `hbraidEx` of `MarkedPhiPoweredTransportSplit.assemble` written exactly as
-- Transport the existential braid equation from explicit cells to the selected frame.
-- Conjugation handles an arbitrary coordinate change; for two Appendix families
-- the unit-scalar comparison below also gives the equation with the same action.
set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData D) = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono))) :
    let D := MarkedPhiPoweredTransportSplit.rootData D
    let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
    let hr : D.radius = markedRootPlumbingRadius := hr
    let href := href
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ (j : Fin 17)
        (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      coordinates (comparison D hm (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R (β (loop j))⁻¹) (coordinates (comparison D hm y)) := by
  intro D' hm hr' href' β loop
  obtain ⟨A⟩ := appendix_cells_nonempty
  obtain ⟨hv, he, ht⟩ := appendix_cells_attachments A
  obtain ⟨R, hR⟩ := marked_reference_cocycle_pullback_braid D' hr' href' hcover hmono hP
    A hv he ht
  let M := (A.coordinatesOf hv he ht).symm.trans markedReferencePrymParabolicCoordinates
  refine ⟨conjAction M R, fun j E y ↦ ?_⟩
  exact hbraid_conj (fun z ↦ transport (a := index D') (b := index D')
      (atAnchor D' hr' href' E).val (atAnchor D' hr' href' E).property z)
    (fun z ↦ xcoords(A, hv, he, ht) (comparison D' hm z))
    (fun z ↦ coordinates (comparison D' hm z)) M
    (fun z ↦ rational_change (A.coordinatesOf hv he ht) markedReferencePrymParabolicCoordinates _)
    _ (fun z ↦ hR j E z) y

set_option maxHeartbeats 400000 in
/-- The cocycle value at the point-push image of an interval class: the computation of
`point_push_meridian_parameters_aux` with `w` and `w⁻¹` exchanged, giving the
increment with coefficient plus the centre order.
Source: `point_push_meridian_parameters_aux` (the trivial action and the value of the
powered conjugator). -/
private theorem point_push_image_parameters
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v)
    (hval : ∀ t, u (poweredAppendixClasses t) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)
    (t : Fin 20)
    (hin : Fin.ofNat 20 (plumbingLeft j - 1) ≤ t ∧ t ≤ Fin.ofNat 20 (plumbingRight j - 1)) :
    let δ := poweredAppendixClasses t
    let w := (poweredSlitConjugator poweredAppendixClasses j t)⁻¹
    u w⁻¹ + (ρ w⁻¹).toAdd (u δ + (ρ δ).toAdd (u w)) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t +
        (1 - printedParabolicTuple t) *ᵥ ((markedRootPlumbingCenterOrder : ParabolicK) •
          printedIntervalCycleParameterIncrement j i t) := by
  intro δ w
  have hc := MarkedReferenceMeridianPointPushProofs.tuple_mulVec_c
    (parabolicParameters (printedParabolicLambda i))
  have hδ : u δ = pc_c printedParabolicTuple
      (parabolicParameters (printedParabolicLambda i)) t := hval t
  have hδρ : ∀ v, (ρ δ).toAdd v = printedParabolicTuple t *ᵥ v := hρ t
  let l : Fin 20 := Fin.ofNat 20 (plumbingLeft j - 1)
  let r : Fin 20 := Fin.ofNat 20 (plumbingRight j - 1)
  have ht : l ≤ t ∧ t ≤ r := hin
  have hb := MarkedReferenceMeridianPointPushProofs.interval_bounds j
  have hle : l.val ≤ r.val := hb.1
  have hr19 : r.val < 19 := hb.2.1
  have hpar : l.val % 2 = 0 ∨ r.val % 2 = 1 := hb.2.2.1
  have hper1 : markedRootPlumbingHurwitzPeriod j = 1 → l.val % 2 = 0 ∧ r.val % 2 = 1 :=
    hb.2.2.2.1
  have hper := hb.2.2.2.2
  let Iv := MarkedReferenceMeridianPointPushProofs.interval l r
  let P := (Iv.reverse.map poweredAppendixClasses).prod
  let M := (Iv.reverse.map printedParabolicTuple).prod
  let F := (Iv.map printedParabolicTuple).prod
  let c := pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i))
  let W := MarkedReferenceMeridianPointPushProofs.foldValue c Iv
  have hw : w = P ^ markedRootPlumbingExponent j := by
    change (poweredSlitConjugator poweredAppendixClasses j t)⁻¹ = _
    rw [poweredSlitConjugator]
    rw [if_pos ht, inv_inv]
    rfl
  have hρP : ∀ v, (ρ P).toAdd v = M *ᵥ v :=
    MarkedReferenceMeridianPointPushProofs.action_list_prod ρ poweredAppendixClasses hρ
      Iv.reverse
  have huP : u P = -(M *ᵥ W) :=
    MarkedReferenceMeridianPointPushProofs.cocycle_list_prod ρ u hu poweredAppendixClasses
      hρ c hval hc Iv
  have hMF : M * F = 1 := by
    have h := MarkedReferenceMeridianPointPushProofs.tuple_list_mul_reverse Iv.reverse
    rwa [List.reverse_reverse] at h
  obtain ⟨hsum, hprod⟩ := MarkedReferenceMeridianPointPushProofs.interval_prefix_sum c
    (r.val - l.val) l r (by omega)
  have hr' : (r + 1).val = r.val + 1 := Fin.val_add_one_of_lt' (by omega)
  have hQF : pc_Q printedParabolicTuple l * F = pc_Q printedParabolicTuple (r + 1) :=
    hprod (r + 1) hr'
  have hQl := MarkedReferenceMeridianPointPushProofs.prefix_sq l
  have hQr := MarkedReferenceMeridianPointPushProofs.prefix_sq (r + 1)
  have hvalue : pc_Q printedParabolicTuple l *ᵥ
      (∑ s ∈ Finset.univ.filter (fun s : Fin 20 ↦ l ≤ s ∧ s ≤ r),
        parabolicSignedValues (printedParabolicLambda i) s) = W := by
    have hf : parabolicSignedValues (printedParabolicLambda i) =
        fun s ↦ pc_Q printedParabolicTuple s *ᵥ c s :=
      funext fun s ↦ (parabolicParameters_Qc _ s).symm
    rw [MarkedReferenceMeridianPointPushProofs.interval_sum, hf, hsum, Matrix.mulVec_mulVec,
      hQl, Matrix.one_mulVec]
  have hinc : printedIntervalCycleParameterIncrement j i t =
      if markedRootPlumbingHurwitzPeriod j = 1 then W else W + F *ᵥ W := by
    rw [printedIntervalCycleParameterIncrement]
    dsimp only
    rw [if_pos ht, hvalue]
    rfl
  -- the point push acts trivially and its cocycle value is `-6` times the increment
  obtain ⟨hwt, huw⟩ : (∀ v, (ρ w).toAdd v = v) ∧
      u w = -((markedRootPlumbingCenterOrder : ParabolicK) •
        printedIntervalCycleParameterIncrement j i t) := by
    by_cases h1 : markedRootPlumbingHurwitzPeriod j = 1
    · obtain ⟨hl0, hr1⟩ := hper1 h1
      have hQl1 : pc_Q printedParabolicTuple l = 1 := by
        rw [printedParabolicTuple_prefix, if_pos hl0]
      have hQr1 : pc_Q printedParabolicTuple (r + 1) = 1 := by
        rw [printedParabolicTuple_prefix, if_pos (show (r + 1).val % 2 = 0 by omega)]
      have hF : F = 1 := by rw [← hQr1, ← hQF, hQl1, one_mul]
      have hM : M = 1 := by rw [← hMF, hF, mul_one]
      have hPt : ∀ v, (ρ P).toAdd v = v := fun v ↦ by rw [hρP, hM, Matrix.one_mulVec]
      have he : markedRootPlumbingExponent j = markedRootPlumbingCenterOrder := by
        rw [markedRootPlumbingExponent, markedRootPlumbingSemisimplePeriod, h1, mul_one,
          mul_one]
      refine ⟨fun v ↦ ?_, ?_⟩
      · rw [hw, he]
        exact MarkedReferenceMeridianPointPushProofs.action_pow_trivial ρ P hPt _ v
      · rw [hw, he, MarkedReferenceMeridianPointPushProofs.cocycle_pow_trivial ρ u hu P hPt,
          huP, hM, Matrix.one_mulVec, hinc, if_pos h1, ← Nat.cast_smul_eq_nsmul ParabolicK,
          smul_neg]
    · have h2 : markedRootPlumbingHurwitzPeriod j = 2 := hper.resolve_left h1
      have hFF : F * F = 1 := by
        rcases hpar with hl0 | hr1
        · have hQl1 : pc_Q printedParabolicTuple l = 1 := by
            rw [printedParabolicTuple_prefix, if_pos hl0]
          rw [hQl1, one_mul] at hQF
          rw [hQF, hQr]
        · have hQr1 : pc_Q printedParabolicTuple (r + 1) = 1 := by
            rw [printedParabolicTuple_prefix, if_pos (show (r + 1).val % 2 = 0 by omega)]
          have hFl : F = pc_Q printedParabolicTuple l := by
            rw [← one_mul F, ← hQl, mul_assoc, hQF, hQr1, mul_one]
          rw [hFl, hQl]
      have hMeq : M = F := by rw [← mul_one M, ← hFF, ← mul_assoc, hMF, one_mul]
      have hP2t : ∀ v, (ρ (P ^ 2)).toAdd v = v := fun v ↦ by
        rw [pow_two, map_mul, toAdd_mul, AddAut.add_apply, hρP, hρP, Matrix.mulVec_mulVec,
          hMeq, hFF, Matrix.one_mulVec]
      have he : P ^ markedRootPlumbingExponent j = (P ^ 2) ^ markedRootPlumbingCenterOrder := by
        rw [markedRootPlumbingExponent, markedRootPlumbingSemisimplePeriod, h2, mul_one,
          mul_comm, ← pow_mul]
      refine ⟨fun v ↦ ?_, ?_⟩
      · rw [hw, he]
        exact MarkedReferenceMeridianPointPushProofs.action_pow_trivial ρ _ hP2t _ v
      · rw [hw, he,
          MarkedReferenceMeridianPointPushProofs.cocycle_pow_trivial ρ u hu _ hP2t, pow_two,
          hu, hρP, huP, hinc, if_neg h1, ← Nat.cast_smul_eq_nsmul ParabolicK,
          Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMeq, hFF, Matrix.one_mulVec]
        module
  have hwinv : ∀ v, (ρ w⁻¹).toAdd v = v := fun v ↦ by
    calc (ρ w⁻¹).toAdd v = (ρ w).toAdd ((ρ w⁻¹).toAdd v) := (hwt _).symm
      _ = (ρ (w * w⁻¹)).toAdd v := by rw [map_mul, toAdd_mul, AddAut.add_apply]
      _ = v := by rw [mul_inv_cancel, map_one, toAdd_one, AddAut.zero_apply]
  rw [MarkedReferenceMeridianPointPushProofs.cocycle_inv_trivial ρ u hu w hwt, hwinv, huw, hδ,
    hδρ, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

set_option maxHeartbeats 400000 in
/-- The `(b₂, b₆)` increment of the turn `2` read at the class `2`, first coordinate.
Source: main's `signedColumn` (`MarkedReferenceMeridianSignedColumnChecks.lean`). -/
private theorem turn_two_increment :
    (((1 - printedParabolicTuple 2) *ᵥ ((markedRootPlumbingCenterOrder : ParabolicK) •
      printedIntervalCycleParameterIncrement 2 (Sum.inr 1) 2)) 0).re = 18 := by
  have h := MarkedReferenceMeridianGeometry.signedColumn.1
  rw [signedIntervalCocycleColumn, meridianParameters, sub_sub_cancel_left, pc_c, Pi.neg_apply,
    Pi.smul_apply, Matrix.mulVec_neg, Pi.neg_apply, QuadraticAlgebra.re_neg] at h
  linarith

set_option maxHeartbeats 400000 in
/-- Orientation: for every cocycle system with the printed local values, on the turn `j = 2`, basis
vector `Sum.inr 1` and class `t = 2`, the point-push preimage reads `-18` in the first coordinate
(the entry of `1 - 6 N_2` that the consumers use) and the image reads `+18` (the entry of
`(1 - 6 N_2)⁻¹ = 1 + 6 N_2`), so the two conventions give different readouts. Both sides are
computed from the cocycle law, without the statements. Source: `point_push_cocycle_on_lasso`,
`point_push_meridian_parameters` and `point_push_image_parameters`. -/
private theorem orientation_at_two (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) :
    ∃ q : Π, referenceMeridianEndpoint 2 q = poweredAppendixClasses 2 ∧
      (u (Sum.inr 1) q 0).re = (pc_c printedParabolicTuple
        (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 0).re - 18 ∧
      (u (Sum.inr 1) (referenceMeridianEndpoint 2 (poweredAppendixClasses 2)) 0).re =
        (pc_c printedParabolicTuple
          (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 0).re + 18 ∧
      u (Sum.inr 1) (referenceMeridianEndpoint 2 (poweredAppendixClasses 2)) ≠
        u (Sum.inr 1) q := by
  obtain ⟨q, hq, huq⟩ := point_push_cocycle_on_lasso 2 2 ρ (u (Sum.inr 1)) (hu.1 _) _ rfl
  have hpre := huq.trans (point_push_meridian_parameters 2 (Sum.inr 1) ρ (u (Sum.inr 1))
    (hu.1 _) hu.2.1 (hu.2.2 _) 2)
  have hm : pc_c printedParabolicTuple (meridianParameters 2 (Sum.inr 1)) 2 =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 -
        (1 - printedParabolicTuple 2) *ᵥ ((markedRootPlumbingCenterOrder : ParabolicK) •
          printedIntervalCycleParameterIncrement 2 (Sum.inr 1) 2) := by
    rw [pc_c, pc_c, meridianParameters, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub]
  have himg : u (Sum.inr 1) (referenceMeridianEndpoint 2 (poweredAppendixClasses 2)) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 +
        (1 - printedParabolicTuple 2) *ᵥ ((markedRootPlumbingCenterOrder : ParabolicK) •
          printedIntervalCycleParameterIncrement 2 (Sum.inr 1) 2) := by
    have hi := point_push_image_parameters 2 (Sum.inr 1) ρ (u (Sum.inr 1)) (hu.1 _) hu.2.1
      (hu.2.2 _) 2 (by decide)
    dsimp only at hi
    rw [inv_inv, map_add] at hi
    rw [powered_meridian_endpoint_interval_word 2 2]
    rw [hu.1, hu.1, map_mul, toAdd_mul, AddAut.add_apply, add_assoc]
    exact hi
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [hpre, hm, Pi.sub_apply, QuadraticAlgebra.re_sub, turn_two_increment]
  · rw [himg, Pi.add_apply, QuadraticAlgebra.re_add, turn_two_increment]
  · intro heq
    have h0 := congrArg (fun v : V ↦ (v 0).re) heq
    rw [himg, hpre, hm, Pi.add_apply, Pi.sub_apply, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_sub, turn_two_increment] at h0
    linarith

-- The orientation check on the cocycles of `marked_reference_appendix_cocycles`: the
-- binders `ρ u hu` of the readout are inhabited, and on them the preimage and the image
-- of the class `2` under the turn `2` read `-18` and `+18`.
set_option maxHeartbeats 400000 in
example : ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V) (q : Π),
    referenceMeridianEndpoint 2 q = poweredAppendixClasses 2 ∧
      (u (Sum.inr 1) q 0).re = (pc_c printedParabolicTuple
        (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 0).re - 18 ∧
      (u (Sum.inr 1) (referenceMeridianEndpoint 2 (poweredAppendixClasses 2)) 0).re =
        (pc_c printedParabolicTuple
          (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 0).re + 18 := by
  obtain ⟨ρ, u, hu⟩ := marked_reference_appendix_cocycles
  obtain ⟨q, hq, hpre, himg, -⟩ := orientation_at_two ρ u hu
  exact ⟨ρ, u, q, hq, hpre, himg⟩

-- Direction, transport side (1): `transport` along the compact lift pulls a character
-- back along `factorMark` of `atAnchor`, on every period.
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover) (hF : IsCoveringMap (puncturedConfigurationMap F))
    (j : Fin 17) (L : CompactLift F hF j)
    (x : HQ ((Geo).toPrymFamily.fiber (index D)).X 1)
    (l : ((Geo).factor (index D)).lattice C(index D)) :
    ((Geo).factor (index D)).h1 C(index D)
        (transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property x) l =
      ((Geo).factor (index D)).h1 C(index D) x
        (MarkedReferencePrymMotion.factorMark (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property l) :=
  MarkedReferencePrymMotion.transport_apply _ _ x l

/-- Reading an equivariant self-map through an equality of covers keeps the map.
Source: `Eq.rec` on the equality. -/
private theorem heq_val_of_cover_eq {X Y : GaloisCurveCover PrintedReflectionGroup 20}
    (hc : X = Y) (s : {e : X.C ≃ₜ X.C // ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x}) :
    HEq (hc ▸ s : {e : Y.C ≃ₜ Y.C // ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x}).val
      s.val := by
  subst hc
  rfl

-- Direction, transport side (2): `atAnchor` is the inverse `L.val.symm` of the compact
-- lift, read on the anchor cover through `centre_eq`.
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover) (hF : IsCoveringMap (puncturedConfigurationMap F))
    (j : Fin 17) (L : CompactLift F hF j) :
    HEq (atAnchor D hr href L).val L.val.symm := by
  unfold atAnchor
  exact heq_val_of_cover_eq _ _

-- Direction, transport side (3): the compact lift covers the endpoint of the reference
-- sweep, and that endpoint restricted to the punctured fibre is the map whose action on
-- the fibre group is `referenceMeridianEndpoint j`.
example (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (L : CompactLift F hF j)
    (x : (centreCover referenceParameter).C) :
    (centreCover referenceParameter).map (L.val x) =
      (MarkedFullBaseMeridianMotion.referenceSweep j).val.2
        ((centreCover referenceParameter).map x) :=
  L.property.2.1 x

example (j : Fin 17) :
    ∃ (E : C(FibreSpace, FibreSpace))
      (hE : E (centreInfinity referenceParameter) = centreInfinity referenceParameter),
      referenceMeridianEndpoint j = FundamentalGroup.mapOfEq E hE ∧
        ∀ z, (E z).val = (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 z.val :=
  ⟨_, _, rfl, fun _ ↦ rfl⟩

-- `hlocalOf` of `MarkedPhiPoweredTransportSplit.assemble`
-- (`MarkedPhiPoweredTransportSplitDefs.lean:215-226`) with its binder types copied, at `rootData D`,
-- read in the explicit coordinates `A.coordinatesOf hv he ht`: the new statement applied.
set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData D) = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    let D := MarkedPhiPoweredTransportSplit.rootData D
    let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
    let hr : D.radius = markedRootPlumbingRadius := hr
    let href := href
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
    ∀ R : Braid →* Matrix I I ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
        xcoords(A, hv, he, ht) (comparison D hm (transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
          Matrix.toLin' (R (β (loop j))⁻¹) (xcoords(A, hv, he, ht) (comparison D hm y))) →
      ∀ j, R (β (loop j))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j :=
  marked_reference_cells_braid_local_values (MarkedPhiPoweredTransportSplit.rootData D) hr href
    hcover hmono hP A hv he ht

-- Both `A`-coordinate binders of `assemble` at once, with no cell binder: one `R` satisfies the
-- pullback equation (statement 5) and has the Appendix A local values (the new statement); the
-- objects are obtained from the named theorems, not re-elaborated.
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono))) :
    ∃ (A : AppendixCells) (hv : Function.Injective A.cells.vert)
      (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells))
      (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) (R : Braid →* Matrix I I ParabolicK),
      (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
        xcoords(A, hv, he, ht)
          (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
          (transport (a := index D) (b := index D)
            (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
          Matrix.toLin' (R (β(D) (loop(D, j)))⁻¹)
            (xcoords(A, hv, he, ht)
              (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y))) ∧
      ∀ j, R (β(D) (loop(D, j)))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  obtain ⟨A⟩ := appendix_cells_nonempty
  obtain ⟨hv, he, ht⟩ := appendix_cells_attachments A
  obtain ⟨R, hR⟩ := marked_reference_cocycle_pullback_braid D hr href hcover hmono hP A hv he ht
  exact ⟨A, hv, he, ht, R, hR,
    marked_reference_cells_braid_local_values D hr href hcover hmono hP A hv he ht R hR⟩

-- The braid readout in explicit cells, for every choice of `A`: at the meridian `2`, on the
-- cycle with coordinates `e_{Sum.inr 1}`, the transport reads the column of `1 - 6 N_2`
-- (statements 2, 3 and 4 in coordinates `A.coordinatesOf`, with `local_of_positive`), whose
-- `Sum.inl 1` entry has rational part `-18`.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem readout_at_two (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (E : CompactLift (printedCommonWindowFamily hcover hmono) hP 2) :
    (xcoords(A, hv, he, ht) (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
      (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property
        ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
          (xcoords(A, hv, he, ht).symm (Pi.single (Sum.inr 1) (1 : ParabolicK))))))
      (Sum.inl 1)).re = -18 := by
  let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
  obtain ⟨R, hR⟩ := marked_plumbing_appendix_braid_representation
  obtain ⟨ρ, u, hu, hpush⟩ :=
    marked_reference_point_push_readout hcover hmono hP D hm hr href A hv he ht
  have hbr := marked_reference_braid_of_point_push_coordinates (A.coordinatesOf hv he ht) D hm
    markedRootPlumbingExponent false R hr href (printedCommonWindowFamily hcover hmono) hP
    (local_of_positive D R hR) ρ u hu hpush
  let y := (comparison D hm).symm
    (xcoords(A, hv, he, ht).symm (Pi.single (Sum.inr 1) (1 : ParabolicK)))
  have hy : xcoords(A, hv, he, ht) (comparison D hm y) =
      Pi.single (Sum.inr 1) (1 : ParabolicK) := by
    simp only [y, LinearEquiv.apply_symm_apply]
  have h := hbr 2 E y
  rw [hy, local_of_positive D R hR 2, Matrix.toLin'_apply, Matrix.mulVec_single_one] at h
  have hentry :
      ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = -18 := by
    decide +kernel
  change (xcoords(A, hv, he, ht) (comparison D hm (transport (a := index D) (b := index D)
    (atAnchor D hr href E).val (atAnchor D hr href E).property y)) (Sum.inl 1)).re = -18
  rw [h]
  exact hentry

set_option maxHeartbeats 400000 in
/-- The full generator-2 column on the sixth Appendix basis vector, measured on the
actual compact lift. Source: G34 v1.5, Lemma 8.1 and Appendix A (checked against source). -/
public theorem compact_lift_generator_two_b6_column (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (E : CompactLift (printedCommonWindowFamily hcover hmono) hP 2) :
    let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
    let coord := xcoords(A, hv, he, ht)
    let y := (comparison D hm).symm (coord.symm (Pi.single (Sum.inr 1) (1 : ParabolicK)))
    coord (comparison D hm (transport (a := index D) (b := index D)
      (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
      fun k ↦ (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2) k (Sum.inr 1) := by
  dsimp only
  let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
  obtain ⟨R, hR⟩ := marked_plumbing_appendix_braid_representation
  obtain ⟨ρ, u, hu, hpush⟩ :=
    marked_reference_point_push_readout hcover hmono hP D hm hr href A hv he ht
  have hbr := marked_reference_braid_of_point_push_coordinates (A.coordinatesOf hv he ht) D hm
    markedRootPlumbingExponent false R hr href (printedCommonWindowFamily hcover hmono) hP
    (local_of_positive D R hR) ρ u hu hpush
  let y := (comparison D hm).symm
    (xcoords(A, hv, he, ht).symm (Pi.single (Sum.inr 1) (1 : ParabolicK)))
  have hy : xcoords(A, hv, he, ht) (comparison D hm y) =
      Pi.single (Sum.inr 1) (1 : ParabolicK) := by
    simp only [y, LinearEquiv.apply_symm_apply]
  have h := hbr 2 E y
  rw [hy, local_of_positive D R hR 2, Matrix.toLin'_apply, Matrix.mulVec_single_one] at h
  exact h

#print axioms compact_lift_generator_two_b6_column

-- Choice independence (the braid readout): the `-18` entry holds for every explicit family, so
-- it does not depend on the choice of `A`; two families give the same value.
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A A' : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri)
    (E : CompactLift (printedCommonWindowFamily hcover hmono) hP 2) :
    (xcoords(A, hv, he, ht) (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
      (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property
        ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
          (xcoords(A, hv, he, ht).symm (Pi.single (Sum.inr 1) (1 : ParabolicK))))))
      (Sum.inl 1)).re =
    (xcoords(A', hv', he', ht') (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
      (transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property
        ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
          (xcoords(A', hv', he', ht').symm (Pi.single (Sum.inr 1) (1 : ParabolicK))))))
      (Sum.inl 1)).re := by
  rw [readout_at_two D hr href hcover hmono hP A hv he ht E,
    readout_at_two D hr href hcover hmono hP A' hv' he' ht' E]

/-- An `hbraid` equation survives a change of coordinates by a unit scalar, with the same matrix.
Source: `LinearMap.map_smul` (the scalar commutes with every matrix, in particular `1 - 6 N_j`). -/
private theorem hbraid_unit {W : Type*} (T : W → W) (c c' : W → I → ParabolicK)
    (u : ParabolicKˣ) (hc : ∀ x, c' x = (u : ParabolicK) • c x) (B : Matrix I I ParabolicK)
    (hb : ∀ y, c (T y) = Matrix.toLin' B (c y)) (y : W) :
    c' (T y) = Matrix.toLin' B (c' y) := by
  rw [hc, hc, hb, LinearMap.map_smul]

-- Choice independence (statement 5, by `appendix_cells_coordinates_unit`): one action `R` works
-- for every explicit family. Two families give coordinates differing by a unit scalar, which
-- commutes with `R`, so the `hbraid` equation transfers with the same `R`.
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono))) :
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ (A : AppendixCells) (hv : Function.Injective A.cells.vert)
      (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells))
      (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
      (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      xcoords(A, hv, he, ht)
        (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
        (transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R (β(D) (loop(D, j)))⁻¹)
          (xcoords(A, hv, he, ht)
            (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y)) := by
  obtain ⟨A₀⟩ := appendix_cells_nonempty
  obtain ⟨hv₀, he₀, ht₀⟩ := appendix_cells_attachments A₀
  obtain ⟨R, hR⟩ := marked_reference_cocycle_pullback_braid D hr href hcover hmono hP
    A₀ hv₀ he₀ ht₀
  refine ⟨R, fun A hv he ht j E y ↦ ?_⟩
  obtain ⟨u, hu⟩ := appendix_cells_coordinates_unit A₀ A hv₀ he₀ ht₀ hv he ht
  exact hbraid_unit _ _ _ u (fun x ↦ hu _) _ (fun z ↦ hR j E z) y

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- The real part of the signed generator-two matrix entry in row b₂, column b₆.
Source: G34, *Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3)* v1.5,
§8.1 and Appendix A (checked against source). -/
public theorem meridian_two_b6_parameter_entry :
    ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
      (Sum.inl 1) (Sum.inr 1)).re = -18 := by
  decide +kernel

set_option maxHeartbeats 400000 in
/-- The identity action fails the printed-family braid equation in the selected frame.
Source: G34, *Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3)* v1.5,
§8.1, Lemma 8.1 and Appendix A (checked against source). -/
public theorem identity_misses_meridian_two_b6
    (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono))) :
    ¬ ∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      coordinates
        (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
        (transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' ((1 : Braid →* Matrix I I ParabolicK) (β(D) (loop(D, j)))⁻¹)
          (coordinates (comparison D
            (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y)) := by
  intro hidentity
  let A := markedReferenceAppendixCellFamily
  let ha := appendix_cells_attachments A
  have hlocal := marked_reference_cells_braid_local_values D hr href hcover hmono hP
    A ha.1 ha.2.1 ha.2.2 (1 : Braid →* Matrix I I ParabolicK) hidentity 2
  rw [MonoidHom.one_apply] at hlocal
  have hentry := congrArg (fun M : Matrix I I ParabolicK ↦ (M (Sum.inl 1) (Sum.inr 1)).re) hlocal
  change ((1 : Matrix I I ParabolicK) (Sum.inl 1) (Sum.inr 1)).re = _ at hentry
  rw [Matrix.one_apply_ne Sum.inl_ne_inr, meridian_two_b6_parameter_entry] at hentry
  norm_num at hentry

#print axioms meridian_two_b6_parameter_entry
#print axioms identity_misses_meridian_two_b6

-- `R := 1` fails the conclusion of `marked_reference_cocycle_pullback_braid` for every explicit
-- family: at the meridian `2`, on the cycle with coordinates `e_{Sum.inr 1}`, `R := 1` reads `0`
-- at `Sum.inl 1`, while the transport reads `-18` (`readout_at_two`).
set_option maxHeartbeats 400000 in
example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ¬ ∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      xcoords(A, hv, he, ht)
        (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
        (transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' ((1 : Braid →* Matrix I I ParabolicK) (β(D) (loop(D, j)))⁻¹)
          (xcoords(A, hv, he, ht) (comparison D
            (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y)) := by
  intro h1
  obtain ⟨E⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep
    (printedCommonWindowFamily hcover hmono) hP 2
  have h18 := readout_at_two D hr href hcover hmono hP A hv he ht E
  rw [h1 2 E, MonoidHom.one_apply, Matrix.toLin'_one, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    Pi.single_eq_of_ne Sum.inl_ne_inr] at h18
  norm_num at h18

-- The two entries of `1 ∓ 6 N_2` paired with the readouts above.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
example :
    ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = -18 ∧
      ((1 + (markedRootPlumbingCenterOrder : ParabolicK) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = 18 := by
  decide +kernel

-- Axiom audit of the statement (an error here if `sorryAx` appears).
/-- info: 'HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout.marked_reference_appendix_cocycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_reference_appendix_cocycles

-- Axiom audit of the plumbing winding, and of the twist winding derived
-- from it and the two winding-layer statements.
/-- info: 'HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout.marked_plumbing_cross_ratio_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_plumbing_cross_ratio_winding

/-- info: 'HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout.marked_plumbing_twist_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_plumbing_twist_winding

#print axioms readout_at_two

-- Split of the twist winding: the cross-ratio unit of the interval `5` (labels `4 3 5 6`)
-- applied at `marked_plumbing_cross_ratio_winding`, obtained from `cross_ratio_unit`; on
-- its own turn the logarithm gains `2πi`, so the constant logarithm `0` is excluded.
example :
    ∃ θ : C(unitInterval, ℂ), θ 1 - θ 0 = 2 * Real.pi * Complex.I ∧ θ ≠ 0 := by
  obtain ⟨u, hu⟩ := HodgeLean.Foundations.NonzeroWinding.cross_ratio_unit (n := 20)
    (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft 5 + 19))
    (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft 5 + 18))
    (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight 5 + 19))
    (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight 5))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨θ, -, hθ1⟩ := marked_plumbing_cross_ratio_winding 5 5 u hu
  rw [if_pos rfl, Int.cast_one, one_mul] at hθ1
  refine ⟨θ, hθ1, fun h0 ↦ ?_⟩
  rw [h0, ContinuousMap.zero_apply, ContinuousMap.zero_apply, sub_zero] at hθ1
  exact absurd hθ1.symm (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

set_option maxHeartbeats 400000 in
/-- The closed generator pair `c₂ c₃` reads `ω - 1` on the printed basis vector `Sum.inr 1`. -/
public theorem appendix_cells_slot_reading_generator_pair
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) t))
    (β : Path MarkedReferenceAppendixCells.appendixBasepoint
      MarkedReferenceAppendixCells.appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
      FundamentalGroup.map ⟨MarkedReferenceAppendixCells.referenceMove.symm,
        MarkedReferenceAppendixCells.referenceMove.symm.continuous⟩
        (centreInfinity referenceParameter) (poweredAppendixClasses 2 * poweredAppendixClasses 3))
    (lift : Path (A.sheet : (markedPrintedCover printedCoverBase).puncturedSurface) A.sheet)
    (hlift : ∀ s, (markedPrintedCover printedCoverBase).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (markedPrintedCover printedCoverBase).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (markedPrintedCover printedCoverBase).puncturedSurface) :
        (markedPrintedCover printedCoverBase).C))
    (z : hg2_H1 ℤ (markedPrintedCover printedCoverBase).root)
    (hz : hg8_H1map A.cells z =
      ((AlgebraicTopology.Singular.SingularChainComplex ℤ
        (TopCat.of (markedPrintedCover printedCoverBase).C)).sc 1).moduleCatHomologyClass
          (loopCycle ℤ loop)) :
    (printedCurveFactor (markedPrintedCover printedCoverBase)).cellularKCharacters
        (markedPrintedCover printedCoverBase) A.cells hv he ht
        ((A.coordinatesOf hv he ht).symm (printedParabolicBasis.equivFun (Submodule.Quotient.mk
          (⟨_, printedParabolicParameters_mem (Sum.inr 1)⟩ : pc_Z printedParabolicTuple)))) z =
      g34b_ω - 1 := by
  obtain ⟨hρ, hval, -, -⟩ := slot_reading_left_at_two ρ u hu
  rw [← neg_sub (1 : ParabolicK) g34b_ω, ← hval]
  exact (appendix_cells_slot_reading A hv he ht _ _ (LinearEquiv.apply_symm_apply _ _) ρ u hu
    _ hρ β hβ lift hlift loop hloop z hz).symm

set_option maxHeartbeats 400000 in
/-- For the closed generator pair, the zero slot is rejected by the real part of the reading. -/
public theorem appendix_cells_slot_reading_reject_zero_slot
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) t))
    (β : Path MarkedReferenceAppendixCells.appendixBasepoint
      MarkedReferenceAppendixCells.appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
      FundamentalGroup.map ⟨MarkedReferenceAppendixCells.referenceMove.symm,
        MarkedReferenceAppendixCells.referenceMove.symm.continuous⟩
        (centreInfinity referenceParameter) (poweredAppendixClasses 2 * poweredAppendixClasses 3))
    (lift : Path (A.sheet : (markedPrintedCover printedCoverBase).puncturedSurface) A.sheet)
    (hlift : ∀ s, (markedPrintedCover printedCoverBase).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (markedPrintedCover printedCoverBase).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (markedPrintedCover printedCoverBase).puncturedSurface) :
        (markedPrintedCover printedCoverBase).C))
    (z : hg2_H1 ℤ (markedPrintedCover printedCoverBase).root)
    (hz : hg8_H1map A.cells z =
      ((AlgebraicTopology.Singular.SingularChainComplex ℤ
        (TopCat.of (markedPrintedCover printedCoverBase).C)).sc 1).moduleCatHomologyClass
          (loopCycle ℤ loop)) :
    (printedCurveFactor (markedPrintedCover printedCoverBase)).cellularKCharacters
        (markedPrintedCover printedCoverBase) A.cells hv he ht
        ((A.coordinatesOf hv he ht).symm (printedParabolicBasis.equivFun (Submodule.Quotient.mk
          (⟨_, printedParabolicParameters_mem (Sum.inr 1)⟩ : pc_Z printedParabolicTuple)))) z ≠ 0 := by
  rw [appendix_cells_slot_reading_generator_pair A hv he ht ρ u hu β hβ lift hlift loop hloop z hz]
  intro hzero
  have hre := congrArg (fun x : ParabolicK ↦ x.re) hzero
  norm_num [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero,
    parabolic_omega_coordinates] at hre

#print axioms appendix_cells_slot_reading_generator_pair
#print axioms appendix_cells_slot_reading_reject_zero_slot

-- The cellular-to-period link on smooth closed loops: a cellular class of `A.cells`
-- whose singular class is that of a smooth loop has the lattice period of that loop
-- (`attachedPeriodEquiv_apply` and the defining property of `b6m_period_comparison`). 
example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (z : hg2_H1 ℤ (markedPrintedCover printedCoverBase).root)
    (γ : b3_SmoothLoop ℂ (markedPrintedCover printedCoverBase).C)
    (hz : hg8_H1map A.cells z = b6m_loopClass (markedPrintedCover printedCoverBase).C γ) :
    attachedPeriodEquiv (markedPrintedCover printedCoverBase) A.cells hv he ht z =
      b3_latticePeriod ℂ (markedPrintedCover printedCoverBase).C γ := by
  rw [attachedPeriodEquiv_apply, hz]
  exact (b6m_period_comparison (markedPrintedCover printedCoverBase).C).choose_spec γ

-- The open link, elaborated as a proposition only and
-- not asserted: the singular class of every continuous closed loop on the compact surface is the
-- class of a smooth loop. With it, the closed lift `loop` of the slot reading has a lattice period.
example : Prop :=
  ∀ loop : C(UnitAddCircle, (markedPrintedCover printedCoverBase).C),
    ∃ γ : b3_SmoothLoop ℂ (markedPrintedCover printedCoverBase).C,
      b6m_loopClass (markedPrintedCover printedCoverBase).C γ =
        ((AlgebraicTopology.Singular.SingularChainComplex ℤ
          (TopCat.of (markedPrintedCover printedCoverBase).C)).sc 1).moduleCatHomologyClass
            (loopCycle ℤ loop)

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
