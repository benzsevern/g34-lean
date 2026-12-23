module

public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingFrameDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
public import HodgeLean.Foundations.Program.G34Native.MarkedActualRationalComparisonDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredRoute
public import HodgeLean.Foundations.Program.G34Native.MarkedT1IntegralDataChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingMeridian
public import HodgeLean.Foundations.Program.G34Native.BoundaryRecordOnPositiveSlit

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift
public import Mathlib.Analysis.Calculus.Deriv.Basic

import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingFieldComparison
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPushProofs
import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliers
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySelectedLimit
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalMonodromy

/-! Implication from the signed based return and the retained derivative germ.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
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
local notation "limitPlane" => e1_limitHodge (marked_diagonal_variation D)
  (MarkedDiagonalIntegralDataOf.reference D) 1
local notation "Geo" => markedPrintedGeometricPrymFamily

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)

set_option maxHeartbeats 400000 in
/-- The fibrewise comparison of the slit variation with the printed Prym fibres, taken as
explicit data, together with the three laws the pin chain uses: the radius and anchor of
its powered reading, and a flat rational action carried by the comparison to the quadratic
action of the selected fibre. The instance read from `integralAssembly` is
`G34ActualPins.slitComparison` in `Assembly.ActualPins`.
Source: G34 v1.5, §8.2, Lemma 8.3 (checked against source).
Assembly instrument: assumes the listed premises. -/
structure G34SlitComparisonPin where
  /-- The slit integral data, including the fibrewise comparison `data.compare`. -/
  data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select
  /-- The powered reading has the root plumbing radius. -/
  radius_eq : (MarkedPhiPoweredTransportSplit.rootData data).radius = markedRootPlumbingRadius
  /-- The powered reading is anchored at the reference parameter. -/
  anchor_eq : boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData data) =
    MarkedFullBaseGlobalSheet.referenceParameter
  /-- A flat rational action which the comparison carries to the quadratic action. -/
  flat_quadratic_action :
    ∃ A : ∀ b, Module.End ℚ ((MarkedPhiPoweredTransportSplit.rootData data).variation.L.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        (MarkedPhiPoweredTransportSplit.rootData data).variation.L.transport p (A b x) =
          A d ((MarkedPhiPoweredTransportSplit.rootData data).variation.L.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (MarkedPhiPoweredTransportSplit.rootData data).compare b hb (A b x) =
          ((Prym).fiber (markedRootPlumbingSelector markedRootPlumbingExponent
            ⟨_, (MarkedPhiPoweredTransportSplit.rootData data).chart_mem b hb⟩)).W.J
            ((MarkedPhiPoweredTransportSplit.rootData data).compare b hb x)

set_option maxHeartbeats 400000 in
/-- Factor-lattice automorphisms of the anchor curve, indexed by the deck-equivariant
self-homeomorphisms, taken as explicit data with the one law the pin chain uses: each
mark commutes with the quadratic operator of the printed factor. No law ties `mark e` to
the homeomorphism `e`; the index only records where the paper's period comparison along
`e` would sit, and that tie is a hypothesis. The instance read from
`retainedCoverPeriodMark`, which is the period comparison along `e`, is
`G34ActualPins.curvePeriodMarks` in `Assembly.ActualPins`.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
structure G34CurvePeriodMarkPin (slitPin : G34SlitComparisonPin) where
  /-- A factor-lattice automorphism indexed by a deck-equivariant homeomorphism (not tied to it). -/
  mark : ∀ e : ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).C ≃ₜ
      ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).C,
    (∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) →
      ((Geo).factor (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).lattice
          ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))) ≃+
        ((Geo).factor (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).lattice
          ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data)))
  /-- Each mark commutes with the quadratic operator of the factor. -/
  mark_operator : ∀ e he l,
    mark e he (((Geo).factor (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).operator
        ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))) l) =
      ((Geo).factor (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))).operator
        ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData slitPin.data))) (mark e he l)

namespace G34CurvePeriodMarkPin

set_option maxHeartbeats 400000 in
/-- Pull characters back along a factor lattice mark.
Source: `CurveFactorData.h1` and `markedCharacters`. -/
@[expose] def characterTransport {a b : PrintedCoverIndex}
    (m : ((Geo).factor a).lattice ((Geo).cover a) ≃+ ((Geo).factor b).lattice ((Geo).cover b)) :
    HQ ((Prym).fiber b).X 1 ≃ₗ[ℚ] HQ ((Prym).fiber a).X 1 :=
  ((((Geo).factor b).h1 ((Geo).cover b)).trans (markedCharacters m)).trans
    (((Geo).factor a).h1 ((Geo).cover a)).symm

set_option maxHeartbeats 400000 in
/-- Evaluate the transported class on a period of the source factor.
Source: `markedCharacters` and the inverse target Betti marking. -/
theorem characterTransport_apply {a b : PrintedCoverIndex}
    (m : ((Geo).factor a).lattice ((Geo).cover a) ≃+ ((Geo).factor b).lattice ((Geo).cover b))
    (x : HQ ((Prym).fiber b).X 1) (l : ((Geo).factor a).lattice ((Geo).cover a)) :
    ((Geo).factor a).h1 ((Geo).cover a) (characterTransport m x) l =
      ((Geo).factor b).h1 ((Geo).cover b) x (m l) := by
  let p := ((Geo).factor a).h1 ((Geo).cover a)
  let q := ((Geo).factor b).h1 ((Geo).cover b)
  change p (p.symm (markedCharacters m (q x))) l = q x (m l)
  exact congrArg (fun χ : ((Geo).factor a).lattice ((Geo).cover a) →+ ℚ ↦ χ l)
    (p.apply_symm_apply (markedCharacters m (q x)))

set_option maxHeartbeats 400000 in
/-- A mark commuting with the quadratic operators transports the quadratic actions.
Source: `CurveFactorData.h1_quadratic` and `Geo.quadratic_fixed`. -/
theorem characterTransport_quadratic {a b : PrintedCoverIndex}
    (m : ((Geo).factor a).lattice ((Geo).cover a) ≃+ ((Geo).factor b).lattice ((Geo).cover b))
    (hop : ∀ l, m (((Geo).factor a).operator ((Geo).cover a) l) =
      ((Geo).factor b).operator ((Geo).cover b) (m l))
    (x : HQ ((Prym).fiber b).X 1) :
    characterTransport m (((Prym).fiber b).W.J x) =
      ((Prym).fiber a).W.J (characterTransport m x) := by
  apply (((Geo).factor a).h1 ((Geo).cover a)).injective
  apply AddMonoidHom.ext
  intro l
  change ((Geo).factor a).h1 ((Geo).cover a)
      (characterTransport m ((((Geo).factor b).fiber ((Geo).cover b)).W.J x)) l =
    ((Geo).factor a).h1 ((Geo).cover a) ((((Geo).factor a).fiber ((Geo).cover a)).W.J
      (characterTransport m x)) l
  let A := (Geo).factor a
  let B := (Geo).factor b
  let C := (Geo).cover a
  let D' := (Geo).cover b
  calc
    _ = B.h1 D' ((B.fiber D').W.J x) (m l) :=
      characterTransport_apply m ((B.fiber D').W.J x) l
    _ = B.h1 D' x (B.operator D' (m l)) := B.h1_quadratic D' x (m l)
    _ = B.h1 D' x (m (A.operator C l)) := congrArg (B.h1 D' x) (hop l).symm
    _ = A.h1 C (characterTransport m x) (A.operator C l) :=
      (characterTransport_apply m x (A.operator C l)).symm
    _ = _ := (A.h1_quadratic C (characterTransport m x) l).symm

set_option maxHeartbeats 400000 in
/-- Implication from the dual period comparison along one meridian: the comparison at the
anchor carries the local monodromy to the character transport of a lattice mark that
realizes the inverse period transport.
Source: `b2b_dualTransport_apply` and `characterTransport_apply`. -/
theorem meridian_flat (data : Data) (j : Fin 17)
    (m' : ((Geo).factor (index data)).lattice ((Geo).cover (index data)) ≃+
      ((Geo).factor (index data)).lattice ((Geo).cover (index data)))
    (Hs : b2_LatticeLocalSystem (boundary_punctured 17))
    (m : Hs.fiber (boundaryAnchor data) ≃+ ((Geo).factor (index data)).lattice ((Geo).cover (index data)))
    (e : data.variation.L.fiber (boundaryAnchor data) ≃ₗ[ℚ] b2b_dual (Hs.fiber (boundaryAnchor data)))
    (hdual : ∀ x, e (boundary_monodromy data.variation (fun _ ↦ data.reference) j x) =
      (b2b_dualLocalSystem Hs).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ data.reference) j)))) (e x))
    (heval : ∀ x l, ((Geo).factor (index data)).h1 ((Geo).cover (index data))
      (data.compare (boundaryAnchor data) data.reference_pos x) (m l) = e x l)
    (hperiod : ∀ l, m' (m l) = m ((Hs.transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ data.reference) j))))).symm l)) :
    ∀ x, data.compare (boundaryAnchor data) data.reference_pos
        (boundary_monodromy data.variation (fun _ ↦ data.reference) j x) =
      characterTransport m' (data.compare (boundaryAnchor data) data.reference_pos x) := by
  intro x
  apply (((Geo).factor (index data)).h1 ((Geo).cover (index data))).injective
  apply AddMonoidHom.ext
  intro period
  have hmarked (l : Hs.fiber (boundaryAnchor data)) :
      ((Geo).factor (index data)).h1 ((Geo).cover (index data))
          (data.compare (boundaryAnchor data) data.reference_pos
            (boundary_monodromy data.variation (fun _ ↦ data.reference) j x)) (m l) =
        ((Geo).factor (index data)).h1 ((Geo).cover (index data))
          (characterTransport m' (data.compare (boundaryAnchor data) data.reference_pos x)) (m l) := by
    let γ : Path.Homotopic.Quotient (boundaryAnchor data) (boundaryAnchor data) :=
      FundamentalGroup.toPath (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ data.reference) j)))
    have hcontragredient :
        e (boundary_monodromy data.variation (fun _ ↦ data.reference) j x) =
          (e x) ∘ₗ (Hs.transport γ).symm.toIntLinearEquiv.toLinearMap :=
      (hdual x).trans (b2b_dualTransport_apply Hs γ (e x))
    calc
      _ = e (boundary_monodromy data.variation (fun _ ↦ data.reference) j x) l := heval _ l
      _ = e x ((Hs.transport γ).symm l) :=
        congrArg (fun f : b2b_dual (Hs.fiber (boundaryAnchor data)) ↦ f l) hcontragredient
      _ = ((Geo).factor (index data)).h1 ((Geo).cover (index data))
            (data.compare (boundaryAnchor data) data.reference_pos x) (m ((Hs.transport γ).symm l)) :=
        (heval _ _).symm
      _ = ((Geo).factor (index data)).h1 ((Geo).cover (index data))
            (data.compare (boundaryAnchor data) data.reference_pos x) (m' (m l)) :=
        congrArg (fun p ↦ ((Geo).factor (index data)).h1 ((Geo).cover (index data))
          (data.compare (boundaryAnchor data) data.reference_pos x) p) (hperiod l).symm
      _ = _ := (characterTransport_apply m' (data.compare (boundaryAnchor data) data.reference_pos x)
        (m l)).symm
  simpa only [m.apply_symm_apply] using hmarked (m.symm period)

end G34CurvePeriodMarkPin

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxHeartbeats 400000 in
/-- The fixed Weil fibre underlying the retained rational marking. -/
@[expose] def retainedSeedFibre (seed : wtr_Domain 4) : wtr_Variety 4 :=
  weil_period_fibre 3 1 (by norm_num) seed

@[simp] theorem retainedSeedFibre_eq (seed : wtr_Domain 4) :
    retainedSeedFibre seed = weil_period_fibre 3 1 (by norm_num) seed := rfl

set_option maxHeartbeats 400000 in
/-- The printed Prym fibre at the selected retained point. -/
@[expose] def retainedPrymFibre (t : marked_smoothing_domain W) : wtr_Variety 4 :=
  (Prym).fiber (retainedSmoothingSelector t)

@[simp] theorem retainedPrymFibre_eq (t : marked_smoothing_domain W) :
    retainedPrymFibre t = (Prym).fiber (retainedSmoothingSelector t) := rfl

namespace G34RetainedPeriodPin

set_option maxHeartbeats 400000 in
/-- Rational marking at each selected fibre. -/
@[expose] def Marking (seed : wtr_Domain 4) : Type :=
  ∀ t : marked_smoothing_domain W, HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ]
      HQ (retainedPrymFibre t).X 1

set_option maxHeartbeats 400000 in
/-- Compatibility of the marking with the quadratic actions. -/
@[expose] def RespectsQuadraticAction {seed : wtr_Domain 4} (mark : Marking seed) : Prop :=
  ∀ t x, mark t ((retainedSeedFibre seed).W.J x) =
      (retainedPrymFibre t).W.J (mark t x)

set_option maxHeartbeats 400000 in
/-- Compatibility of the marking with the polarization vectors. -/
@[expose] def RespectsPolarization {seed : wtr_Domain 4} (mark : Marking seed) : Prop :=
  ∀ t, exteriorPower.map 2 (mark t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (retainedSeedFibre seed).X)
        (retainedSeedFibre seed).pol) =
      polarizationVec (torusCohomology_cupProductOf (retainedPrymFibre t).X)
        (retainedPrymFibre t).pol

set_option maxHeartbeats 400000 in
/-- Agreement of the marked graph with the selected filtration. -/
@[expose] def RespectsFiltration {seed : wtr_Domain 4} (mark : Marking seed) (period : Base → Period) : Prop :=
  ∀ t : marked_smoothing_domain W,
    (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
      ((mark t).toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) =
      b60c_F (retainedPrymFibre t)

set_option maxHeartbeats 400000 in
/-- Coordinates on the positive eigenspace of each selected fibre. -/
@[expose] def PositiveMarking : Type :=
  ∀ t : marked_smoothing_domain W,
    ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      Module.End.eigenspace ((retainedPrymFibre t).W.J.baseChange ℂ)
        (2 * hp_embed g34b_ω + 1)

set_option maxHeartbeats 400000 in
/-- Paths from the diagonal reference lift to principal lifts. -/
@[expose] def PrincipalPaths : Type :=
  ∀ b : boundary_punctured 17,
    Path (fun _ ↦ (D).reference) (boundary_principalLift b)

end G34RetainedPeriodPin

variable {slitPin} in
set_option maxHeartbeats 400000 in
/-- Compare the reference fibre via the projected supplied principal-lift path.
Source: G34 v1.5, §8.2, Lemma 8.3 and Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed path and marking data. -/
@[expose] def G34RetainedPeriodPin.referenceComparison
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :=
  let z := boundary_principalLift b
  let γ := (((principalPath b).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_principalLift b).symm)
  ((D).compare b hb).toLinearMap.baseChange ℂ ∘ₗ
    ((D).variation.L.transport (Path.Homotopic.Quotient.mk γ)).toLinearMap.baseChange ℂ ∘ₗ
    e1_expNil (-(∑ j, (z j : ℂ) • (e1_monodromyLog (T(j))).baseChange ℂ))


/-- Include the supplied positive marking into the selected cohomology.
Source: G34 v1.5, §8.2, Lemma 8.3 and Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34RetainedPeriodPin.printedInclusion
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (t : marked_smoothing_domain W) :=
  (Submodule.subtype _).comp (positiveMark t).toLinearMap

/-- Untwist the graph of the supplied period.
Source: G34 v1.5, §8.2, Lemma 8.3 and Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34RetainedPeriodPin.frame
    (period : Base → Period) (ε : ℤ)
    (powers : Fin 17 → ℕ) (t : Base) :=
  (MarkedFullSlitMarking.printedUntwist ε powers t).toContinuousLinearMap.comp
    (boundary_graphInclusion ((Matrix.toLin' (wtr_toMat 4 (period t))).toContinuousLinearMap))

/-- The supplied period lands in the split domain.
Source: G34 v1.5, §8.2, Lemma 8.3 and Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises. -/
theorem g34_retained_period_maps (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period)) :
    MapsTo period V (wtr_Domain 4 : Set Period) :=
  mapsTo

set_option maxHeartbeats 400000 in
/-- The isogeny uses the literal fibre selected over the retained slit.
Source: G34 v1.5, §8.2, Lemma 8.3 and Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises. -/
theorem g34_retained_selected_fibre_isogeny (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (u : Base) (hu : u ∈ V) :
    wtr_KIsog ((Prym).fiber (retainedSmoothingSelector ⟨u, hu⟩))
      (boundary_g34_universalFamily.univ ⟨period u, g34_retained_period_maps period mapsTo hu⟩) := by
  rw [boundary_g34_universalFamily_fibres]
  let t : marked_smoothing_domain W := ⟨u, hu⟩
  exact weil_isogeny_at_marked_period 3 1 (by norm_num) _ seed _
    (mark t) (hJ t) (hpol t) (filtration_eq t)

set_option maxHeartbeats 400000 in
/-- Implication from flat action on the selected eigenspace.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem selected_limit_rank_of_flat_action
    {U : TopologicalSpace.Opens Base} {select : marked_smoothing_domain U → PrintedCoverIndex}
    (data : MarkedDiagonalIntegralData U select)
    (leftMark : Ambient ≃ₗ[ℂ] (marked_diagonal_operator data).eigenspace root)
    (A : ∀ b, Module.End ℚ (data.variation.L.fiber b))
    (hflat : ∀ {b d} (p : Path.Homotopic.Quotient b d) x,
      data.variation.L.transport p (A b x) = A d (data.variation.L.transport p x))
    (hmark : ∀ b hb x, data.compare b hb (A b x) =
      ((Prym).fiber (select ⟨_, data.chart_mem b hb⟩)).W.J (data.compare b hb x))
    (hunip : ∀ j, IsNilpotent
      ((boundary_monodromy data.variation (fun _ ↦ data.reference) j).toLinearMap - 1)) :
    let eig := (marked_diagonal_operator data).eigenspace root
    let embed := eig.subtype ∘ₗ leftMark.toLinearMap
    let plane := e1_limitHodge (marked_diagonal_variation data) data.reference 1
    Module.finrank ℂ (plane.comap embed) = 4 := by
  let eig := (marked_diagonal_operator data).eigenspace root
  let embed := eig.subtype ∘ₗ leftMark.toLinearMap
  let plane := e1_limitHodge (marked_diagonal_variation data) data.reference 1
  have hslit (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : data.variation.L.fiber b) :
      A b x = marked_slit_rational_operator data b hb x := by
    apply (data.compare b hb).injective
    unfold marked_slit_rational_operator
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hmark b hb x
  have hcomm {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d)
      (hb : ∀ j, 0 < (b.val j).re) (hd : ∀ j, 0 < (d.val j).re) (x : data.variation.L.fiber b) :
      data.variation.L.transport p (marked_slit_rational_operator data b hb x) =
        marked_slit_rational_operator data d hd (data.variation.L.transport p x) := by
    rw [← hslit b hb x, ← hslit d hd (data.variation.L.transport p x)]
    exact hflat p x
  obtain ⟨hprojection, hrank⟩ := marked_root_limit_projected_rank data
    (fun p x ↦ hcomm p data.reference_pos data.reference_pos x)
    (fun b hb ↦ ⟨RetainedSmoothingMarking.principalPath (fun _ ↦ data.reference) b,
      fun x ↦ hcomm _ data.reference_pos hb x⟩) hunip true
  change plane.map (marked_root_limit_projector data root) = plane ⊓ eig at hprojection
  have hinj : Function.Injective embed :=
    eig.subtype_injective.comp leftMark.injective
  have hrange : LinearMap.range embed = eig := by
    unfold embed
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  have he := (Submodule.equivMapOfInjective embed hinj (plane.comap embed)).finrank_eq
  rw [Submodule.map_comap_eq, hrange, inf_comm eig plane, ← hprojection] at he
  exact he.trans hrank

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Implication from the actual flat rational action and unipotence.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem selected_limit_rank
    (leftMark : Ambient ≃ₗ[ℂ] E)
    (hunip : ∀ j, IsNilpotent (T(j) - 1)) :
    Module.finrank ℂ ((limitPlane).comap ((E).subtype ∘ₗ leftMark.toLinearMap)) = 4 := by
  obtain ⟨A, hflat, hmark⟩ := slitPin.flat_quadratic_action
  exact selected_limit_rank_of_flat_action D leftMark A hflat hmark hunip

/-- Implication from the componentwise logarithm intertwining identities.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
private theorem sum_log_intertwines
    {K : Type*} [AddCommGroup K] [Module ℂ K]
    (embed : Ambient →ₗ[ℂ] K) (matrix : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (log : Fin 17 → Module.End ℂ K)
    (hlog : ∀ j, (log j).comp embed = -(embed.comp (Matrix.toLin' (matrix j))))
    (x : Ambient) :
    embed (Matrix.toLin' (∑ j, matrix j) x) = (-1 : ℂ) • (∑ j, log j) (embed x) := by
  have hj (j : Fin 17) : embed (Matrix.toLin' (matrix j) x) = -(log j (embed x)) := by
    have heq : log j (embed x) = -(embed (Matrix.toLin' (matrix j) x)) :=
      congrArg (fun f : Ambient →ₗ[ℂ] K ↦ f x) (hlog j)
    exact neg_eq_iff_eq_neg.mp heq.symm
  rw [neg_one_smul]
  calc
    embed (Matrix.toLin' (∑ j, matrix j) x) = ∑ j, embed (Matrix.toLin' (matrix j) x) := by
      simp only [map_sum, LinearMap.sum_apply]
    _ = ∑ j, -(log j (embed x)) := Finset.sum_congr rfl fun j _ ↦ hj j
    _ = -((∑ j, log j) (embed x)) := by
      rw [LinearMap.sum_apply, Finset.sum_neg_distrib]

set_option maxHeartbeats 400000 in
/-- The reference periods with the literal selected Prym lattice as target.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def g34_phi_actual_reference_lattice_mark :
    (H).fiber ref ≃+ ((Geo).factor (index D)).lattice ((Geo).cover (index D)) := by
  have hindex : MarkedPrintedUnitSlit.select (MarkedPrintedUnitSlit.point ref (D).reference_pos) =
      index D := by
    apply congrArg (markedRootPlumbingSelector markedRootPlumbingExponent)
    apply Subtype.ext
    exact congrArg (fun r : ℝ ↦ fun j ↦ (r : ℂ) * (ref).val j) (hr).symm
  exact hindex ▸ MarkedActualRationalComparison.actualPeriodMark ref (D).reference_pos

set_option maxHeartbeats 400000 in
/-- The reference dual obtained by evaluating the actual comparison on the marked lattice.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
@[expose] def g34_phi_actual_reference_dual : (L).fiber ref ≃ₗ[ℚ] b2b_dual ((H).fiber ref) :=
  (((D).compare ref (D).reference_pos).trans
    (((Geo).factor (index D)).h1 ((Geo).cover (index D)))).trans
      (MarkedActualRationalComparison.precomposeMark (g34_phi_actual_reference_lattice_mark slitPin)).symm

set_option maxHeartbeats 400000 in
/-- Evaluation of the reference dual through the literal selected lattice mark.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_actual_reference_evaluation (x : (L).fiber ref) (l : (H).fiber ref) :
    ((Geo).factor (index D)).h1 ((Geo).cover (index D))
      ((D).compare ref (D).reference_pos x) ((g34_phi_actual_reference_lattice_mark slitPin) l) =
    (g34_phi_actual_reference_dual slitPin) x l := rfl

set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

set_option maxHeartbeats 400000 in
/-- Explicit Appendix A cells and the selected limit eigenspace marking.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
structure G34PhiAppendixCellPin where
  cells : MarkedReferenceAppendixCells.AppendixCells
  leftMark : Ambient ≃ₗ[ℂ] E
  endpointComparison : HQ ((Prym).fiber (index D)).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1
  endpointQuadratic : ∀ x,
    endpointComparison (((Prym).fiber (index D)).W.J x) =
      (BasePrym).W.J (endpointComparison x)
  compactColumns : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) i,
    let ha := MarkedReferenceAppendixCells.appendix_cells_attachments cells
    let Q := cells.coordinatesOf ha.1 ha.2.1 ha.2.2
    let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
    let A := atAnchor D hr href lift
    Q (action.symm (endpointComparison
      (G34CurvePeriodMarkPin.characterTransport (curvePin.mark A.val A.property)
        (endpointComparison.symm (action (Q.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i))))))) =
      (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
        (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i)

variable {slitPin curvePin} in
/-- Read rational coordinates through the supplied cells.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34PhiAppendixCellPin.rationalCoordinates (pin : G34PhiAppendixCellPin slitPin curvePin) :
    HQ (BasePrym).X 1 ≃ₗ[ℚ] ((Fin 4 ⊕ Fin 4) → ParabolicK) :=
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments pin.cells
  (WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩).symm.trans
    ((pin.cells.coordinatesOf ha.1 ha.2.1 ha.2.2).restrictScalars ℚ)

variable {slitPin curvePin} in
/-- Mark the reference VHS through the endpoint comparison and the supplied Appendix A cells.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34PhiAppendixCellPin.marking (pin : G34PhiAppendixCellPin slitPin curvePin) :
    (L).fiber ref ≃ₗ[ℚ] ((Fin 4 ⊕ Fin 4) → ParabolicK) :=
  (((D).compare ref (D).reference_pos).trans
    pin.endpointComparison).trans
      pin.rationalCoordinates

variable {slitPin curvePin} in
/-- Include the supplied left mark into the reference fibre.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34PhiAppendixCellPin.leftEmbed (pin : G34PhiAppendixCellPin slitPin curvePin) :=
  (E).subtype ∘ₗ pin.leftMark.toLinearMap

variable {slitPin curvePin} in
/-- Pull the limit filtration back to the supplied left mark.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises. -/
@[expose] def G34PhiAppendixCellPin.limitPullback (pin : G34PhiAppendixCellPin slitPin curvePin) :=
  (limitPlane).comap pin.leftEmbed

local notation "Braid" =>
  FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)
local notation "Winding" => (Braid →* Multiplicative (Fin 17 → ℚ))

set_option maxHeartbeats 400000 in
/-- The Appendix A representation constructed from an explicit winding homomorphism.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
The model gives the bare twist the value `1 + ½N_j` at j = 3, 5, 12, which has no paper
counterpart; every route statement evaluates it only at `τ_j^{e_j}`, where it agrees with the
paper (G34 v1.5 §8.1, l.461, l.476).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def g34_phi_powered_braid (winding : Winding) : Braid →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK := by
  let S (a : Fin 17 → ℚ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK :=
    ∑ k, ((markedRootPlumbingCenterOrder : ParabolicK) /
      (markedRootPlumbingExponent k : ParabolicK) * (a k : ParabolicK)) • g34b_N k
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_smul]
  have hSadd (a b : Fin 17 → ℚ) : S (a + b) = S a + S b := by
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.add_apply, Rat.cast_add, mul_add, add_smul]
  have hSS (a b : Fin 17 → ℚ) : S a * S b = 0 := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, g34b_h1 k l, smul_zero, smul_zero]
  refine { toFun := fun g ↦ 1 + S (Multiplicative.toAdd (winding g))
           map_one' := ?_
           map_mul' := fun g g' ↦ ?_ }
  · show 1 + S (Multiplicative.toAdd (winding 1)) = 1
    rw [map_one, toAdd_one, hS0, add_zero]
  · show 1 + S (Multiplicative.toAdd (winding (g * g'))) =
        (1 + S (Multiplicative.toAdd (winding g))) * (1 + S (Multiplicative.toAdd (winding g')))
    rw [map_mul, toAdd_mul, hSadd, add_mul, one_mul, mul_add, mul_one, hSS, add_zero]
    abel

set_option maxHeartbeats 400000 in
/-- The representation evaluates to the signed Appendix A matrix on a powered positive braid.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_powered_braid_positive (winding : Winding)
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (j : Fin 17) :
    g34_phi_powered_braid winding (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  have hc : (markedRootPlumbingExponent j : ParabolicK) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((by decide : ∀ k : Fin 17, markedRootPlumbingExponent k ≠ 0) j)
  change 1 + (∑ k, ((markedRootPlumbingCenterOrder : ParabolicK) /
      (markedRootPlumbingExponent k : ParabolicK) *
        ((Multiplicative.toAdd
          (winding (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹)) k : ParabolicK)) • g34b_N k) = _
  rw [map_inv, map_pow, hWinding j, toAdd_inv, toAdd_pow,
    toAdd_ofAdd, Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [Pi.neg_apply, Pi.smul_apply, Pi.single_apply, if_neg hk, smul_zero, neg_zero,
        Rat.cast_zero, mul_zero, zero_smul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim),
    Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Rat.cast_neg,
    Rat.cast_natCast, mul_neg, div_mul_cancel₀ _ hc]

set_option quotPrecheck false in
local notation "basedBraid(" j ")" =>
  markedPhiReferenceTorusBraid (fun _ ↦ (D).reference) markedRootPlumbingExponent false
    (FundamentalGroup.fromPath (loop(j)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The signed matrix value on the actual based meridian.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_powered_braid_local (winding : Winding)
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (j : Fin 17) :
    g34_phi_powered_braid winding (basedBraid(j))⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j :=
  MarkedReferenceBraidReadout.local_of_positive D _ (g34_phi_powered_braid_positive winding hWinding) j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Compact point-push readout for the explicit powered braid representation.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_powered_braid_compact (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (winding : Winding)
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (j : Fin 17) (lift : CompactLift Cover hCover j) (y : HQ ((Prym).fiber (index D)).X 1) :
    let coord := appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison
    let A := atAnchor D hr href lift
    coord (G34CurvePeriodMarkPin.characterTransport (curvePin.mark A.val A.property) y) =
      Matrix.toLin' (g34_phi_powered_braid winding (basedBraid(j))⁻¹) (coord y) := by
  let A := atAnchor D hr href lift
  let T := G34CurvePeriodMarkPin.characterTransport (curvePin.mark A.val A.property)
  let cmp := appendixPin.endpointComparison
  let G := (cmp.symm.trans T).trans cmp
  have hT := G34CurvePeriodMarkPin.characterTransport_quadratic (curvePin.mark A.val A.property)
    (curvePin.mark_operator A.val A.property)
  have hcs (z : HQ (BasePrym).X 1) :
      cmp.symm ((BasePrym).W.J z) = ((Prym).fiber (index D)).W.J (cmp.symm z) := by
    apply cmp.injective
    rw [cmp.apply_symm_apply, appendixPin.endpointQuadratic, cmp.apply_symm_apply]
  have hG (x : HQ (BasePrym).X 1) : G ((BasePrym).W.J x) = (BasePrym).W.J (G x) := by
    change cmp (T (cmp.symm ((BasePrym).W.J x))) = (BasePrym).W.J (cmp (T (cmp.symm x)))
    rw [hcs, hT, appendixPin.endpointQuadratic]
  have hy : G (cmp y) = cmp (T y) := by
    change cmp (T (cmp.symm (cmp y))) = cmp (T y)
    rw [cmp.symm_apply_apply]
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments appendixPin.cells
  let Q := appendixPin.cells.coordinatesOf ha.1 ha.2.1 ha.2.2
  have hcol := MarkedReferenceMeridianPointPushProofs.coordinates_of_basis_values
    (BasePrym).W.J (BasePrym).W.J_sq Q G.toLinearMap hG _
    (appendixPin.compactColumns j lift) (cmp y)
  change appendixPin.rationalCoordinates (G (cmp y)) =
    (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
      (appendixPin.rationalCoordinates (cmp y)) at hcol
  rw [hy] at hcol
  change appendixPin.rationalCoordinates (cmp (T y)) = _
  rw [g34_phi_powered_braid_local slitPin winding hWinding j, Matrix.toLin'_apply]
  exact hcol

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Implication from the compact lift and based dual transport comparisons.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_phi_reference_rational_return
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    : ∀ j x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) (appendixPin.marking x) := by
  intro j x
  obtain ⟨lift⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep Cover hCover j
  let A := atAnchor D hr href lift
  have hflat := G34CurvePeriodMarkPin.meridian_flat D j
    (curvePin.mark A.val A.property) H (g34_phi_actual_reference_lattice_mark slitPin) (g34_phi_actual_reference_dual slitPin)
    (hdual j) (g34_phi_actual_reference_evaluation slitPin) (hperiod j lift)
  change (appendixPin.rationalCoordinates ∘ appendixPin.endpointComparison)
    ((D).compare ref (D).reference_pos (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x)) = _
  rw [hflat x]
  refine (g34_phi_powered_braid_compact slitPin curvePin appendixPin winding hWinding j lift
    ((D).compare ref (D).reference_pos x)).trans ?_
  rw [g34_phi_powered_braid_local slitPin winding hWinding j]
  simp only [G34PhiAppendixCellPin.marking, LinearEquiv.trans_apply,
    map_add, Matrix.toLin'_one, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Int.cast_neg, Int.cast_natCast]
  <;> rfl


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Square-zero return and signed actual logarithm on the retained selected frame.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A
(checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_retained_signed_actual_log
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (j : Fin 17) :
    (T(j) - 1) ^ 2 = 0 ∧
      (e1_monodromyLog (T(j))).baseChange ℂ ∘ₗ appendixPin.leftEmbed = -(appendixPin.leftEmbed ∘ₗ Matrix.toLin' M(j)) := by
  have hRational := g34_phi_reference_rational_return slitPin curvePin appendixPin winding hWinding hdual hperiod
  have hsq := marked_plumbing_monodromy_sq_zero_of_rational_comparison D appendixPin.marking
    (fun _ ↦ -(markedRootPlumbingCenterOrder : ℤ)) hRational j
  exact ⟨hsq, marked_transport_log_of_inverse_action (T(j)) appendixPin.leftEmbed (Matrix.toLin' M(j)) hsq
    (hframe_compat_scalarExtension j (hRational j))⟩

local notation "Block" => (Fin 4 → ℂ)
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)

local macro "retainedGraphTransition" u:term:arg : term =>
  `(fun z : Period ↦ flattenGraph (boundary_graphTransition
    (MarkedFullSlitMarking.printedUntwist 1 c $u).toContinuousLinearMap
    (Matrix.toLin' (wtr_toMat 4 z)).toContinuousLinearMap))

local macro "retainedGraphMotion" j:term:arg z:term:arg : term =>
  `(fun a : ℂ ↦ flattenGraph (boundary_graphTransition
    ((ContinuousLinearMap.id ℂ (Block × Block)) +
      a • ((marked_root_limit_chart true).toLinearMap ∘ₗ Matrix.toLin' (g34b_Mlog hp_embed 1 c $j) ∘ₗ
        (marked_root_limit_chart true).symm.toLinearMap).toContinuousLinearMap)
    (Matrix.toLin' (wtr_toMat 4 $z)).toContinuousLinearMap))

-- The `Mblock j`: the upper-right
-- block `fst ∘ chartL ∘ toLin' M(j) ∘ chartL⁻¹ ∘ inr` of the printed logarithm.
local macro "Mblock(" j:term ")" : term =>
  `(LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ
      Matrix.toLin' (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) $j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Assembly from explicit premises at the printed Prym family and split universal family.
Implication from the based braid comparisons and the derivative germ of the retained
untwisted graph in the selected VHS frame.
Source: G34, Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3),
v1.5, §8.1 Lemmas 8.1–8.2, §8.2 Lemma 8.3 and Proposition 8.5, and Appendix A
(checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def g34_actual_periodMap_of_premises
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (hψ_compat_graph : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ V ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily (Prym).fiber := by
  have hreturn := g34_retained_signed_actual_log slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension
  have hunip : ∀ j, IsNilpotent (T(j) - 1) := fun j ↦ ⟨2, (hreturn j).1⟩
  have hlog (j : Fin 17) := (hreturn j).2
  let N := (e1_N (marked_diagonal_variation D) (D).reference).baseChange ℂ
  let log := fun j : Fin 17 ↦ (e1_monodromyLog (T(j))).baseChange ℂ
  have hdiag : N = ∑ j, log j :=
    (congrArg (fun T ↦ T.baseChange ℂ)
      (boundary_diagonal_N (D).variation (D).weight_one (D).effective (D).reference hunip)).trans
        (map_sum (Module.End.baseChangeHom ℚ ℂ _) _ _)
  have hsum (x : Ambient) : appendixPin.leftEmbed (Matrix.toLin' (∑ j, M(j)) x) = (-1 : ℂ) • N (appendixPin.leftEmbed x) := by
    rw [hdiag]
    exact sum_log_intertwines appendixPin.leftEmbed (g34b_Mlog hp_embed 1 c) log hlog x
  have hTate : appendixPin.limitPullback ⊓ LinearMap.range (Matrix.toLin' (∑ j, M(j))) = ⊥ := by
    obtain ⟨hw, heff, hlat⟩ := marked_diagonal_integral_vhs D
    exact boundary_summand_inf_range limitPlane N
      (e1_limitHodge_inf_range_weightOne _ _ hw heff hlat)
      appendixPin.leftEmbed ((E).subtype_injective.comp appendixPin.leftMark.injective)
      _ (-1) hsum
  exact boundary_record_on_positive_slit_normal_form boundary_g34_universalFamily (Prym).fiber
    ((W : Set Base) ∩ (germ : Set Base)) ((W).isOpen.inter germ.isOpen)
    ⟨retained_smoothing_at_degeneration.1, hgerm⟩ period
    (fun u hu ↦ han u ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩)
    (fun _ hu ↦ g34_retained_period_maps period mapsTo ⟨hu.1.1, hu.2⟩)
    (fun u hu ↦ ⟨retainedSmoothingSelector ⟨u, ⟨hu.1.1, hu.2⟩⟩,
      g34_retained_selected_fibre_isogeny seed mark hJ hpol period mapsTo filtration_eq u ⟨hu.1.1, hu.2⟩⟩)
    hp_embed 1 (Or.inl rfl) c (fun _ ↦ by decide)
    appendixPin.limitPullback (selected_limit_rank slitPin appendixPin.leftMark hunip) hTate chart ψ hψ columns hcolumns hcolumns_zero e (by
      intro u hu j
      have hpatch : u ∈ V ∩ (germ : Set Base) := ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩
      rw [he_compat_chart u hpatch, hcolumns_compat_motion u hpatch j]
      exact hderivative u hpatch (hψ_compat_graph u hpatch) j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The retained period record indexed by the actual slit germ for fibre algebraicity.
Source: G34 v1.5, §8.2, Proposition 8.5, and §6, Theorem 6.2 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
def g34_retained_periodMap_on_germ
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (hψ_compat_graph : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ V ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily
      (fun u : {u : Base // u ∈ V ∩ (germ : Set Base)} ↦
        (Prym).fiber (retainedSmoothingSelector ⟨u.val, u.property.1⟩)) := by
  let Φ := g34_actual_periodMap_of_premises slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension
    seed mark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm han chart ψ hψ hscale hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph
    hψ_compat_origin columns hcolumns hcolumns_zero e hcolumns_compat_motion he_compat_chart hderivative
  exact { Φ with
    isog := fun u hu ↦ by
      change u ∈ ((W : Set Base) ∩ (germ : Set Base)) ∩
        (boundary_positiveSlit 17 : Set Base) at hu
      have hslit : u ∈ V := ⟨hu.1.1, hu.2⟩
      exact ⟨⟨u, hslit, hu.1.2⟩, g34_retained_selected_fibre_isogeny seed mark hJ hpol period mapsTo filtration_eq u hslit⟩ }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The assembled period is the literal retained period.
Source: G34 v1.5, §8.2, Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_retained_periodMap_period
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (hψ_compat_graph : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ V ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    : (g34_actual_periodMap_of_premises slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed mark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative).period = period := by
  delta g34_actual_periodMap_of_premises
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The derivative of the literal retained period has full rank at a point of the retained slit.
Source: G34 v1.5, §8.2, Proposition 8.5 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_retained_periodMap_rank
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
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
    (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (limitPeriod : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (hψ : AnalyticAt ℂ ψ 0)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hperiod_compat_vhs : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E)
    (hψ_compat_graph : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u))
    (hψ_compat_origin :
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback)
    (columns : Fin 17 → Base → Period)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hcolumns_zero : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) appendixPin.limitPullback (Pi.single j 1)))
    (e : Base → Period ≃ₗ[ℂ] Period)
    (hcolumns_compat_motion : ∀ u ∈ V ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j)))
    (he_compat_chart : ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v)
    (hderivative : ∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))
    : ∃ t ∈ V ∩ (germ : Set Base), Module.finrank ℂ (LinearMap.range (fderiv ℂ period t : Base →ₗ[ℂ] Period)) = 4 ^ 2 := by
  obtain ⟨t, ht, hrank⟩ := g34b_period_rank boundary_g34_universalFamily (Prym).fiber
    (g34_actual_periodMap_of_premises slitPin curvePin appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed mark hJ hpol period mapsTo limitPeriod filtration_eq positiveMark principalPath
      germ hgerm han chart ψ hψ hscale
      hperiod_compat_marking hperiod_compat_vhs hψ_compat_graph hψ_compat_origin columns hcolumns hcolumns_zero e
      hcolumns_compat_motion he_compat_chart hderivative)
  exact ⟨t, ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩, hrank⟩

#print axioms G34RetainedPeriodPin.printedInclusion
#print axioms G34RetainedPeriodPin.frame
#print axioms G34RetainedPeriodPin.referenceComparison
#print axioms G34PhiAppendixCellPin.rationalCoordinates
#print axioms G34PhiAppendixCellPin.marking
#print axioms G34PhiAppendixCellPin.leftEmbed
#print axioms G34PhiAppendixCellPin.limitPullback
#print axioms g34_phi_reference_rational_return

end HodgeLean.Foundations.Program.G34Native
