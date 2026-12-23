module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryProofs

/-! Implication from the supported meridian sweep, the dual period comparison,
to a compact endpoint and its flat character comparison. The based action also
requires a separate comparison with the inverse braid in the fixed marking. -/

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedFullBaseGlobalSheet (centreCover)
open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferencePrymMotion (factorMark transport)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "factor(" D ")" => (GeometricPrymFamily.factor Geo (index D))
local notation "char(" D ")" => (CurveFactorData.h1 (C(index D)) (factor(D)))
local notation "vhs(" D ", " j ")" =>
  (boundary_monodromy (MarkedDiagonalIntegralDataOf.variation D)
    (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)
local notation "loop(" D ", " j ")" =>
  (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j)))
local notation "compare(" D ")" =>
  (MarkedDiagonalIntegralDataOf.compare D (boundaryAnchor D) (MarkedDiagonalIntegralDataOf.reference_pos D))
local notation "V(" D ")" => (d1_LocalSystem.fiber
  (d1_PolarizedVHS.L (MarkedDiagonalIntegralDataOf.variation D)) (boundaryAnchor D))

set_option maxHeartbeats 400000 in
/-- Extend the endpoint of the lifted powered meridian to a compact deck-equivariant map.
Source: `liftedSweep_zero`, `IsCoveringMap.eq_of_comp_eq` and
`compact_cover_extend_over_motion`. -/
theorem compact_lift_of_sweep
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    Nonempty (CompactLift F hF j) :=
  compact_lift_of_sweep_aux F hF j

set_option maxHeartbeats 400000 in
example
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    Nonempty (CompactLift F hF j) :=
  compact_lift_of_sweep F hF j

set_option maxHeartbeats 400000 in
/-- Compare flat VHS transport with compact pullback by evaluating on the marked period lattice.
Source: `b2b_dualTransport_apply` and `MarkedReferencePrymMotion.transport_apply`. -/
theorem meridian_character_flat_of_periods
    (D : Data) (j : Fin 17)
    (E : C(index D).C ≃ₜ C(index D).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (m : H.fiber (boundaryAnchor D) ≃+ (factor(D)).lattice (C(index D)))
    (e : V(D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D)))
    (hdual : ∀ x, e (vhs(D, j) x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop(D, j))) (e x))
    (heval : ∀ x l, char(D) (compare(D) x) (m l) = e x l)
    (hperiod : ∀ l, factorMark (a := index D) (b := index D) E hE (m l) =
      m ((H.transport (FundamentalGroup.toPath (loop(D, j)))).symm l)) :
    ∀ x, compare(D) (vhs(D, j) x) =
      transport (a := index D) (b := index D) E hE (compare(D) x) :=
  meridian_character_flat_of_periods_aux D j E hE H m e hdual heval hperiod

set_option maxHeartbeats 400000 in
example
    (D : Data) (j : Fin 17)
    (E : C(index D).C ≃ₜ C(index D).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (m : H.fiber (boundaryAnchor D) ≃+ (factor(D)).lattice (C(index D)))
    (e : V(D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D)))
    (hdual : ∀ x, e (vhs(D, j) x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop(D, j))) (e x))
    (heval : ∀ x l, char(D) (compare(D) x) (m l) = e x l)
    (hperiod : ∀ l, factorMark (a := index D) (b := index D) E hE (m l) =
      m ((H.transport (FundamentalGroup.toPath (loop(D, j)))).symm l)) :
    ∀ x, compare(D) (vhs(D, j) x) =
      transport (a := index D) (b := index D) E hE (compare(D) x) :=
  meridian_character_flat_of_periods D j E hE H m e hdual heval hperiod

#print axioms compact_lift_of_sweep
#print axioms meridian_character_flat_of_periods

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
