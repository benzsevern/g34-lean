module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTranslationCocycleProofs

/-! # The translation cocycle of a unit cocycle

Over a field `k`, let `X` carry a relative group law and let `g` be a unit cocycle on an
ordered affine cover of `X`. Right translation by the dual-number point of a tangent vector
at the identity agrees with the first projection modulo `ε`. So the translated transition
unit of `g` divides the projected one with quotient `1 + ε c`, and the coefficients `c`
form a degree-one Čech cocycle that depends linearly on the tangent vector. This module
states that such Čech coordinates (`TranslationCocycle`) exist, for any field and any cover.
The equal-preimage condition is part of the conclusion, not a hypothesis.

Claimed: existence of the coordinates. Not claimed: any identification of their class in
`H¹(X, O_X)`, which is `polarisation_tangent_equiv_H1`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- Every unit cocycle on an ordered affine cover of a scheme with a relative group law over
a field has translation coordinates: projection and translation by a tangent point have
equal preimages, and the translated transition units are the projected ones times
`1 + ε c` for a degree-one Čech cocycle `c` linear in the tangent vector.
Consumer: `AbelianDeformRetwistInputs.exists_translationCocycle` (S4), after the unit
cocycle is pulled back to the closed fibre.
Source: G34 v1.5 §2.1, `subsec:moduli` (moduli setting, checked against source). The equal-preimage
part is `AbelianDeformInvariantDifferentialsSupportPoints.mulRight_tangent_preimage_eq`. -/
theorem nonempty_translationCocycle
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U) :
    Nonempty (TranslationCocycle X G g) :=
  nonempty_translationCocycle_aux X G g

/-- The coordinates give the closed-fibre translation class `Lie X G → H¹`. -/
example {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U) :
    Nonempty (Lie X G →ₗ[k] (AbelianDeformCohomology.structureCech X K).homology 1) :=
  (nonempty_translationCocycle X G g).map TranslationCocycle.onH

#print axioms nonempty_translationCocycle

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
