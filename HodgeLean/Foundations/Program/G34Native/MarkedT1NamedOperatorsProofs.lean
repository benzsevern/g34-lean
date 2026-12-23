module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingFullPeriodOperators

import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperatorsProofs

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

local notation "covering" => global_projection_isCoveringMap
local notation "monodromy" => printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "periods" => (fullBasePeriods covering monodromy walks)
local notation "numerator" => (MarkedFullBasePrymTransport.numerator covering monodromy walks)
local notation "quadratic" => (fun b ↦ AddMonoidHom.toIntLinearMap
  (b4_groupEnd ℂ (C := GaloisCurveCover.C (centreCover b))
    (CurveFactorData.quadratic_coefficient
      (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily (fullBaseIndex b)))))

public theorem marked_t1_named_numerator_flat_aux :
    ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) (x : (periods).fiber b),
      (periods).transport path (numerator b x) = numerator c ((periods).transport path x) := by
  intro b c path x
  exact MarkedFullBasePrymTransport.numerator_transport covering monodromy walks path x

public theorem marked_t1_named_quadratic_flat_aux :
    ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) (x : (periods).fiber b),
      (periods).transport path (quadratic b x) = quadratic c ((periods).transport path x) := by
  intro b c path x
  exact MarkedFullBasePlaneStabilityActionProofs.quadratic_transport covering monodromy walks path x

public theorem marked_t1_named_commute_aux :
    ∀ (b : boundary_punctured 17) (x : (periods).fiber b),
      numerator b (quadratic b x) = quadratic b (numerator b x) := by
  intro b x
  exact (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).commutes x

#print axioms marked_t1_named_numerator_flat_aux
#print axioms marked_t1_named_quadratic_flat_aux
#print axioms marked_t1_named_commute_aux

end HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperatorsProofs
