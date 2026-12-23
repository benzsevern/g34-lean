module

public import HodgeLean.Papers.G34.Assembly.Prop46Milne
public import HodgeLean.Foundations.Library.Curves.JacobianDeckPolarization

/-! # Deck invariance of the canonical theta form on the actual marked Jacobian (HF-4.6a)

For every printed index `s` and every deck element `g`, the complexified pullback
`ρ_J s g = (homPullback (curveJacobianAlgebraicDeck C ha g).hom 1).baseChange ℂ` preserves the
complexified Riemann form
`ω s = (polarizationForm (torusCohomology_cupProductOf J(s).X) (markedMilneData s).nondegenerate)
.baseChange ℂ` of the canonical polarization `markedThetaClass s`.

This is unit HF-4.6a, the input that G32 took as the cover field `pol_inv`. It is the base change of
the generic `curveJacobian_polarizationForm_deck`, through `curveJacobian_algebraicDeck_pullback`.
Implication from `b4_intersectionForm_invariant` (holomorphic automorphisms preserve intersection
numbers). -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.6a: the complexified canonical theta form is deck invariant.** On `ℂ ⊗ H¹(J(s); ℚ)`, the
complexified pullback of every algebraic deck endomorphism preserves the complexified Riemann form
of `markedThetaClass s`. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2 "The character condition", the
paragraph before Proposition 4.6 (`U` is the centralizer of `G` in the symplectic group of
`(H¹(C, ℚ), E)`, and the cup-product form is `G`-invariant), TeX line 267 (checked against source);
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §11.4 (citation not checked against the
text); `curveJacobian_polarizationForm_deck`, `curveJacobian_algebraicDeck_pullback`. -/
public theorem milneForm_deck_invariant (s : PrintedCoverIndex) (g : PrintedReflectionGroup)
    (x y : ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1) :
    let cover := markedPrintedGeometricPrymFamily.cover s
    let deck := curveJacobianAlgebraicDeck cover.C cover.holomorphic_action g
    let ω := (polarizationForm (torusCohomology_cupProductOf (MarkedOccurrenceData.jac s).X)
      (markedMilneData s).nondegenerate).baseChange ℂ
    ω ((homPullback deck.hom 1).baseChange ℂ x) ((homPullback deck.hom 1).baseChange ℂ y) =
      ω x y := by
  intro cover deck ω
  have hpol : (markedMilneData s).pol = markedThetaClass s := rfl
  exact curveJacobian_deck_polarizationForm_baseChange cover.C cover.holomorphic_action
    (hpol.trans rfl) (markedMilneData s).nondegenerate g x y

end Prop46

#print axioms Prop46.milneForm_deck_invariant

end HodgeLean.Foundations.Program.G34Native
