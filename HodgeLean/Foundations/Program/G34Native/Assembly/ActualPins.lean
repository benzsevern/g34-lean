module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap
public import HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonal
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredRoute
public import HodgeLean.Foundations.Program.G34Native.MarkedT1IntegralDataChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion

/-! # The chosen instances of the explicit slit and curve pins

The pin chain in `Assembly.PeriodMap` and `Assembly.Top` takes the fibrewise slit comparison
(`G34SlitComparisonPin`) and the curve period marks (`G34CurvePeriodMarkPin`) as explicit
premises. This file checks that the values chosen earlier, `MarkedActualDiagonal.actualD`
(from `MarkedFullBasePrymTransport.integralData`) and `factorMark` (from
`retainedCoverPeriodMark`), satisfy the stated laws, so the earlier route still
instantiates both binders.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualPins

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferencePrymMotion (factorMark)

local notation "polarized" => actual_t1_polarized_family
local notation "polarization" => actual_t1_integralData_hQ_actual
local notation "unitData" => MarkedActualDiagonal.actualD polarized polarization
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- The chosen slit datum `actualD` satisfies the three laws of `G34SlitComparisonPin`.
Source: `actual_t1_integralData_actual_consumer_radius`,
`MarkedActualPoweredRoute.actualD_powered_route_anchor` and
`MarkedActualEigenTransport.actualRationalAction_exists`. -/
theorem actualD_slit_laws :
    (MarkedPhiPoweredTransportSplit.rootData unitData).radius = markedRootPlumbingRadius ∧
    boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData unitData) =
      MarkedFullBaseGlobalSheet.referenceParameter ∧
    ∃ A : ∀ b, Module.End ℚ ((MarkedPhiPoweredTransportSplit.rootData unitData).variation.L.fiber b),
      (∀ {b d} (p : Path.Homotopic.Quotient b d) x,
        (MarkedPhiPoweredTransportSplit.rootData unitData).variation.L.transport p (A b x) =
          A d ((MarkedPhiPoweredTransportSplit.rootData unitData).variation.L.transport p x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (MarkedPhiPoweredTransportSplit.rootData unitData).compare b hb (A b x) =
          ((Prym).fiber (markedRootPlumbingSelector markedRootPlumbingExponent
            ⟨_, (MarkedPhiPoweredTransportSplit.rootData unitData).chart_mem b hb⟩)).W.J
            ((MarkedPhiPoweredTransportSplit.rootData unitData).compare b hb x) :=
  ⟨actual_t1_integralData_actual_consumer_radius,
    MarkedActualPoweredRoute.actualD_powered_route_anchor polarized polarization,
    MarkedActualEigenTransport.actualRationalAction_exists polarized
      (actual_t1_integralData_hF polarized) polarization⟩

set_option maxHeartbeats 400000 in
/-- The slit pin read from the chosen datum `actualD`.
Source: `actualD_slit_laws`. -/
def slitComparison : G34SlitComparisonPin where
  data := unitData
  radius_eq := actualD_slit_laws.1
  anchor_eq := actualD_slit_laws.2.1
  flat_quadratic_action := actualD_slit_laws.2.2

theorem slitComparison_data : slitComparison.data = unitData := rfl

set_option maxHeartbeats 400000 in
/-- The chosen factor mark `factorMark` commutes with the quadratic operator of the factor.
Source: `MarkedReferencePrymMotion.periodGroupEnd` and `retainedCoverPeriodMark_action`. -/
theorem factorMark_operator {a : PrintedCoverIndex}
    (e : ((Geo).cover a).C ≃ₜ ((Geo).cover a).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x)
    (l : ((Geo).factor a).lattice ((Geo).cover a)) :
    factorMark e he (((Geo).factor a).operator ((Geo).cover a) l) =
      ((Geo).factor a).operator ((Geo).cover a) (factorMark e he l) := by
  apply Subtype.ext
  change retainedCoverPeriodMark e (b4_groupEnd ℂ ((Geo).factor a).quadratic_coefficient l.val) =
    b4_groupEnd ℂ ((Geo).factor a).quadratic_coefficient (retainedCoverPeriodMark e l.val)
  exact MarkedReferencePrymMotion.periodGroupEnd (C := (Geo).cover a) (D := (Geo).cover a) e he _ l.val

set_option maxHeartbeats 400000 in
/-- The curve pin read from the chosen marks `factorMark`.
Source: `factorMark_operator`. -/
def curvePeriodMarks : G34CurvePeriodMarkPin slitComparison where
  mark e he := factorMark e he
  mark_operator e he l := factorMark_operator e he l

theorem curvePeriodMarks_mark
    (e : ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData unitData))).C ≃ₜ
      ((Geo).cover (index (MarkedPhiPoweredTransportSplit.rootData unitData))).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    curvePeriodMarks.mark e he = factorMark e he := rfl

/-- The character transport of the chosen mark is the earlier `transport`.
Source: the definitions of `G34CurvePeriodMarkPin.characterTransport` and
`MarkedReferencePrymMotion.transport`. -/
theorem characterTransport_factorMark {a b : PrintedCoverIndex}
    (e : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    G34CurvePeriodMarkPin.characterTransport (factorMark e he) =
      MarkedReferencePrymMotion.transport e he := rfl

/-! ### The nine retained-period binders

The retained period binders of `g34_actual_periodMap_of_premises` and the Top entry points
(`seed`, `retainedMark`, `hJ`, `hpol`, `period`, `mapsTo`, `filtration_eq`, `positiveMark`,
`principalPath`) are read here from `marked_slit_common_rational_marking` at the zero
reference period, the existential that `RetainedSmoothingFrame.period` chooses from. -/

/-- The zero reference period used by the retained rational marking.
Source: `RetainedSmoothingFrame.period` (the reference period `⟨0, wtr_zero_mem 4⟩`). -/
def retainedSeed : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩

set_option maxHeartbeats 400000 in
/-- The common rational marking on the retained slit satisfies both marking laws.
Source: `marked_slit_common_rational_marking` at `retainedSmoothingW`,
`retainedSmoothingSelector` and `retainedSeed`. -/
theorem retained_common_marking_exists :
    ∃ mark : G34RetainedPeriodPin.Marking retainedSeed,
      G34RetainedPeriodPin.RespectsQuadraticAction mark ∧
        G34RetainedPeriodPin.RespectsPolarization mark :=
  marked_slit_common_rational_marking retainedSmoothingW retainedSmoothingSelector retainedSeed

/-- The retained rational marking read from `retained_common_marking_exists`.
Source: `marked_slit_common_rational_marking`. -/
def retainedMarking : G34RetainedPeriodPin.Marking retainedSeed :=
  retained_common_marking_exists.choose

theorem retainedMarking_quadratic :
    G34RetainedPeriodPin.RespectsQuadraticAction retainedMarking :=
  retained_common_marking_exists.choose_spec.1

theorem retainedMarking_polarization :
    G34RetainedPeriodPin.RespectsPolarization retainedMarking :=
  retained_common_marking_exists.choose_spec.2

set_option maxHeartbeats 400000 in
/-- The normalized positive slit period of the retained marking, with its two laws.
Source: `marked_normalized_positive_slit_period`. -/
def retainedPeriodPoint :=
  marked_normalized_positive_slit_period retainedSmoothingW retainedSmoothingSelector retainedSeed
    retainedMarking retainedMarking_quadratic retainedMarking_polarization

/-- The retained period map read from the normalized positive slit period.
Source: `marked_normalized_positive_slit_period`. -/
def retainedPeriod : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ := retainedPeriodPoint.val

/-- The retained period map is the earlier chosen `RetainedSmoothingFrame.period`.
Source: the definitions of `RetainedSmoothingFrame.period` and `retainedPeriod`. -/
theorem retainedPeriod_eq_frame_period : retainedPeriod = RetainedSmoothingFrame.period := rfl

theorem retainedPeriod_mapsTo :
    Set.MapsTo retainedPeriod (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) :=
  retainedPeriodPoint.property.1

theorem retainedPeriod_filtration :
    G34RetainedPeriodPin.RespectsFiltration retainedMarking retainedPeriod :=
  retainedPeriodPoint.property.2

/-- The positive marking of the earlier route, `MarkedFullSlitMarking.positiveMark`.
Source: `marked_slit_common_rational_marking` and `marked_slit_normalized_graph_coordinates`. -/
def retainedPositiveMarking : G34RetainedPeriodPin.PositiveMarking :=
  MarkedFullSlitMarking.positiveMark (s := retainedSmoothingSelector)

/-- Principal-lift paths of the earlier route, chosen in the path-connected product of
upper half planes, for any slit pin.
Source: `RetainedSmoothingMarking.principalPath` (`PathConnectedSpace.somePath`). -/
-- choice-def: existence witness only; any path of this type serves, and it is used solely inside retained_period_binders_realized (never unfolded)
def retainedPrincipalPaths (slitPin : G34SlitComparisonPin) :
    G34RetainedPeriodPin.PrincipalPaths slitPin :=
  fun b ↦ PathConnectedSpace.somePath _ (boundary_principalLift b)

set_option maxHeartbeats 400000 in
/-- The nine retained-period binders are jointly realized: the earlier route supplies the
seed, the marking with its quadratic and polarization laws, a period map into the period
domain respecting the filtration, the positive marking and the principal-lift paths.
Source: `marked_slit_common_rational_marking` and `marked_normalized_positive_slit_period`. -/
theorem retained_period_binders_realized (slitPin : G34SlitComparisonPin) :
    ∃ (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed),
      G34RetainedPeriodPin.RespectsQuadraticAction mark ∧
      G34RetainedPeriodPin.RespectsPolarization mark ∧
      ∃ period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
        Set.MapsTo period (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ))
          (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) ∧
        G34RetainedPeriodPin.RespectsFiltration mark period ∧
        Nonempty G34RetainedPeriodPin.PositiveMarking ∧
        Nonempty (G34RetainedPeriodPin.PrincipalPaths slitPin) :=
  ⟨retainedSeed, retainedMarking, retainedMarking_quadratic, retainedMarking_polarization,
    retainedPeriod, retainedPeriod_mapsTo, retainedPeriod_filtration,
    ⟨retainedPositiveMarking⟩, ⟨retainedPrincipalPaths slitPin⟩⟩

#print axioms slitComparison
#print axioms curvePeriodMarks
#print axioms factorMark_operator
#print axioms retained_period_binders_realized
#print axioms retainedPeriod_filtration

end HodgeLean.Foundations.Program.G34Native.G34ActualPins
