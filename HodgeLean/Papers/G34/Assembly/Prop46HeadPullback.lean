module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46Milne
public import HodgeLean.Foundations.Program.G34Native.CurveFactorJacobianPullback

/-! # Pullback along the pinned head inclusion restricts characters (h46 unit HF-4.7b)

With the head inclusion `milneHeadInc s` pinned to the saturated period inclusion of
`curveFactor_jacobian_closedImmersion` (HF-4.7a), its degree-one pullback is restriction of period
characters of the actual marked cover to the saturated lattice of the Prym head:
`h1 (i^* χ) = (curveJacobian_h1 χ) ∘ (lattice ↪ periods)`.

Implication from `CurveFactorData.h1_homPullback_of_point` and the point formula of
`curveFactor_jacobian_closedImmersion`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.7b.** The degree-one pullback along the pinned head inclusion is restriction of
characters: in the period markings `CurveFactorData.h1` of the Prym head and `curveJacobian_h1` of
the actual marked Jacobian, `i^* χ` is the period character of `χ` restricted to the saturated
lattice of the head. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked
against source); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.2 (citation not
checked against the text); `CurveFactorData.h1_homPullback_of_point`,
`curveFactor_jacobian_closedImmersion`. -/
public theorem milneHead_h1_pullback (s : PrintedCoverIndex)
    (χ : HQ (MarkedOccurrenceData.jac s).X 1) :
    (markedPrintedGeometricPrymFamily.factor s).h1 (markedPrintedGeometricPrymFamily.cover s)
        (homPullback (milneHeadInc s).hom 1 χ) =
      (curveJacobian_h1 (markedPrintedGeometricPrymFamily.cover s).C χ).comp
        ((markedPrintedGeometricPrymFamily.factor s).lattice
          (markedPrintedGeometricPrymFamily.cover s)).subtype.toAddMonoidHom :=
  CurveFactorData.h1_homPullback_of_point (markedPrintedGeometricPrymFamily.cover s)
    (markedPrintedGeometricPrymFamily.factor s) (milneHeadInc s)
    (curveFactor_jacobian_closedImmersion (markedPrintedGeometricPrymFamily.cover s)
      (markedPrintedGeometricPrymFamily.factor s)).choose_spec.2 χ

end Prop46

#print axioms Prop46.milneHead_h1_pullback

end HodgeLean.Foundations.Program.G34Native
