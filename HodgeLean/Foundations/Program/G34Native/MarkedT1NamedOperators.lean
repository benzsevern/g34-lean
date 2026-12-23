module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperatorsProofs

/-! The T1 lattice assembly uses the continued full-base periods and the printed
numerator and quadratic operators at the same indices. These laws specialize
the general transport laws and the commutation carried by the printed factors.
They supply T1-4–6 on the powered plumbing chart for the printed component. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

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

/-- Transport preserves the named numerator at the T1 instance.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.5 (checked against source). -/
public theorem marked_t1_named_numerator_flat :
    ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) (x : (periods).fiber b),
      (periods).transport path (numerator b x) = numerator c ((periods).transport path x) :=
  MarkedT1NamedOperatorsProofs.marked_t1_named_numerator_flat_aux

/-- Transport preserves the named quadratic operator at the T1 instance.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.5 (checked against source). -/
public theorem marked_t1_named_quadratic_flat :
    ∀ {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c) (x : (periods).fiber b),
      (periods).transport path (quadratic b x) = quadratic c ((periods).transport path x) :=
  MarkedT1NamedOperatorsProofs.marked_t1_named_quadratic_flat_aux

/-- The two named operators commute on each T1 fibre.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.5 (checked against source). -/
public theorem marked_t1_named_commute :
    ∀ (b : boundary_punctured 17) (x : (periods).fiber b),
      numerator b (quadratic b x) = quadratic b (numerator b x) :=
  MarkedT1NamedOperatorsProofs.marked_t1_named_commute_aux

#print axioms marked_t1_named_numerator_flat
#print axioms marked_t1_named_quadratic_flat
#print axioms marked_t1_named_commute

end HodgeLean.Foundations.Program.G34Native
