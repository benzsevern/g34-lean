module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualFlatComparisonCompare
import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityProofs

/-! # The flat comparison at the chosen slit pin

At the chosen slit pin `G34ActualPins.slitComparison` (the datum `actualD` read from
`MarkedFullBasePrymTransport.integralData`), `D.variation = b2b_vhs periods ..` holds by the
definition of `D`: it is a conjunct of the existential `marked_relative_prym_integral_data` that `D`
is chosen from (`integralData_variation_compare`). So `actualFlatComparison` is the identity, read
through the defining equality of `D`; it agrees with `D.compare` on the positive slit, and
`actualFlatComparison_monodromy` is a special case of the naturality of the identity, not a
monodromy computation. Nothing here supplies `han`, `hperiod_compat_vhs` or
`hperiod_compat_marking`, and nothing here concerns the extension across the slit (carried by `hψ`
and `hψ_compat_graph`). Assembly instrument: assumes the listed premises. -/

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualFlatComparison

open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly slitPrymMark)
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "covering" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "monodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks₀" => printedCommonWindow_hasWalks covering monodromy
local notation "polarized" => actual_t1_polarized_family
local notation "SlitPeriods" => periods covering monodromy walks₀
local notation "PrymVHS" => b2b_vhs (Fin 17 → ℂ) (SlitPeriods)
  (filtration covering monodromy walks₀) (form covering monodromy walks₀) polarized
local notation "unitData" => G34ActualPins.slitComparison.data
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

/-- The chosen slit pin has radius `markedRootPlumbingRadius`.
Source: `G34SlitComparisonPin.radius_eq` and `MarkedPhiPoweredTransportSplit.rootData`. -/
theorem actual_radius : (unitData).radius = markedRootPlumbingRadius :=
  G34ActualPins.slitComparison.radius_eq

set_option maxHeartbeats 400000 in
/-- The chosen slit datum carries the Prym period VHS and the assembly's comparison, by the
definition of the datum (conjuncts of `marked_relative_prym_integral_data`).
Source: `MarkedFullBasePlaneStability.integralData_variation_compare` at
`actual_t1_polarized_family`. -/
theorem actual_variation_compare :
    (unitData).variation = PrymVHS ∧
      HEq (unitData).compare (integralAssembly covering monodromy walks₀ polarized).choose :=
  MarkedFullBasePlaneStability.integralData_variation_compare covering monodromy walks₀ polarized
    (actual_t1_integralData_hF polarized) actual_t1_integralData_hQ_actual

/-- The identity, read through the defining equality of `D`, on every fibre of the punctured
polydisc, at the chosen slit pin. It is the unique flat comparison agreeing with the slit
comparison at one positive parameter (`actualFlatComparison_unique`).
Source: `flatComparison` and `actual_variation_compare`. -/
def actualFlatComparison (b : boundary_punctured 17) :
    (unitData).variation.L.fiber b ≃ₗ[ℚ] (PrymVHS).L.fiber b :=
  flatComparison covering monodromy walks₀ polarized (unitData) actual_variation_compare.1 b

/-- `actualFlatComparison` is the identity of the Prym period VHS fibre, read through the
equality of the chosen variation with it.
Source: `flatComparison_heq`. -/
theorem actualFlatComparison_heq (b : boundary_punctured 17) :
    HEq (actualFlatComparison b) (LinearEquiv.refl ℚ ((PrymVHS).L.fiber b)) :=
  flatComparison_heq covering monodromy walks₀ polarized (unitData) actual_variation_compare.1 b

/-- `actualFlatComparison` is flat along every path of the punctured polydisc.
Source: `flatComparison_transport`. -/
theorem actualFlatComparison_transport {b d : boundary_punctured 17}
    (p : Path.Homotopic.Quotient b d) (x : (unitData).variation.L.fiber b) :
    actualFlatComparison d ((unitData).variation.L.transport p x) =
      (PrymVHS).L.transport p (actualFlatComparison b x) :=
  flatComparison_transport covering monodromy walks₀ polarized (unitData)
    actual_variation_compare.1 p x

set_option maxHeartbeats 400000 in
/-- On the positive slit, the slit comparison is the assembly's comparison after
`actualFlatComparison`.
Source: `flatComparison_compare`. -/
theorem actualFlatComparison_compare (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : (unitData).variation.L.fiber b) :
    HEq ((unitData).compare b hb x)
      ((integralAssembly covering monodromy walks₀ polarized).choose b hb
        (actualFlatComparison b x)) :=
  flatComparison_compare covering monodromy walks₀ polarized (unitData) actual_radius
    actual_variation_compare.1 actual_variation_compare.2 b hb x

set_option maxHeartbeats 400000 in
/-- Any flat comparison agreeing with the slit comparison at one positive parameter is
`actualFlatComparison`.
Source: `flat_comparison_unique`. -/
theorem actualFlatComparison_unique
    (E : ∀ b, (unitData).variation.L.fiber b ≃ₗ[ℚ] (PrymVHS).L.fiber b)
    (hE : ∀ {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) x,
      E d ((unitData).variation.L.transport p x) = (PrymVHS).L.transport p (E b x))
    (b₀ : boundary_punctured 17) (hb₀ : ∀ j, 0 < (b₀.val j).re)
    (hagree : ∀ x, HEq ((unitData).compare b₀ hb₀ x)
      ((integralAssembly covering monodromy walks₀ polarized).choose b₀ hb₀ (E b₀ x))) :
    E = actualFlatComparison :=
  flat_comparison_unique covering monodromy walks₀ polarized (unitData) E
    actualFlatComparison hE (fun p x ↦ actualFlatComparison_transport p x) b₀ hb₀ hagree
    (actualFlatComparison_compare b₀ hb₀)

set_option maxHeartbeats 400000 in
/-- Equal monodromy around every puncture (a special case of the naturality of the identity
`actualFlatComparison`, so true for any monodromy; not a monodromy computation): at the anchor
of the powered reading of the chosen slit pin (the fibre on which the Top premise `hdual` is
stated), `actualFlatComparison` carries the local monodromy of the slit local system around the
`j`-th puncture to the local monodromy of the Prym period VHS around the same puncture.
Source: `actualFlatComparison_transport` and `boundary_monodromy`. -/
theorem actualFlatComparison_monodromy (j : Fin 17)
    (x : (rootSlit).variation.L.fiber (boundaryAnchor (rootSlit))) :
    actualFlatComparison (boundaryAnchor (rootSlit))
        (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) j x) =
      boundary_monodromy (PrymVHS) (fun _ ↦ (rootSlit).reference) j
        (actualFlatComparison (boundaryAnchor (rootSlit)) x) :=
  actualFlatComparison_transport _ x

#print axioms actual_variation_compare
#print axioms actualFlatComparison
#print axioms actualFlatComparison_transport
#print axioms actualFlatComparison_compare
#print axioms actualFlatComparison_unique
#print axioms actualFlatComparison_monodromy

end HodgeLean.Foundations.Program.G34Native.G34ActualFlatComparison
