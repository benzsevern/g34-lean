module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1IntegralDataProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedActualT1PolarizedFamily

/-! Implication from polarized saturated Prym periods to the two slit comparisons
used by the marked integral data. -/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedUnitSlit (point select)

local notation "covering" => global_projection_isCoveringMap
local notation "monodromy" => printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "H₀" => (MarkedFullBasePrymTransport.periods covering monodromy walks)
local notation "F₀" => (MarkedFullBasePrymTransport.filtration covering monodromy walks)
local notation "Q₀" => (MarkedFullBasePrymTransport.form covering monodromy walks)
local notation "ambient" => (MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks)
local notation "includePeriod" => (MarkedFullBasePrymTransport.inclusion covering monodromy walks)
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- Transport the integral intersection comparison to rational dual polarizations along the chosen period comparison.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem actual_t1_slit_dual_polarization_of_intersection
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (hIntersection : ∀ u v : (H₀).fiber b,
      Q₀ b u v = (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
        (ambient b hb (includePeriod b u)) (ambient b hb (includePeriod b v))) :
    let k := select (point b hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb
    ∀ x y : b2b_dual ((H₀).fiber b),
      b2b_dualForm ((H₀).fiber b) (Q₀ b) x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X) ((Family).nondegenerate k)
          (compare x) (compare y) := actual_t1_slit_dual_polarization_of_intersection_aux h b hb hIntersection

#print axioms actual_t1_slit_dual_polarization_of_intersection

set_option maxHeartbeats 400000 in
/-- Supply the filtration binder by directly specializing
`MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration`
to the actual covering, monodromy and walks on the positive slit.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hF
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    ∀ b hb, ((b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).F 1 b).map
        (((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb))) :=
  MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration covering monodromy walks h

#print axioms actual_t1_integralData_hF

set_option maxHeartbeats 400000 in
/-- Supply the rational polarization binder of the actual full-base integral data on the positive slit.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hQ
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    ∀ b hb x y,
      let k := select (point b hb)
      let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X) ((Family).nondegenerate k)
          (compare x) (compare y) := actual_t1_integralData_hQ_aux h

#print axioms actual_t1_integralData_hQ


set_option maxHeartbeats 400000 in
/-- Supply the rational polarization binder of the actual full-base integral data on the positive slit.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hQ_actual :
    ∀ b hb x y,
      let k := select (point b hb)
      let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks actual_t1_polarized_family).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ actual_t1_polarized_family).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X) ((Family).nondegenerate k)
          (compare x) (compare y) := by
  intro b hb
  exact actual_t1_slit_dual_polarization_of_intersection_aux actual_t1_polarized_family b hb
    (actual_t1_slit_intersection b hb)

#print axioms actual_t1_integralData_hQ_actual


end HodgeLean.Foundations.Program.G34Native
