module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.NoetherianDVRCriterionProofs

/-! # The valuative criterion with discrete valuation rings over a Noetherian base

One statement: a quasi-compact morphism, locally of finite type, to the spectrum
of a Noetherian ring is universally closed once every square from a discrete
valuation ring has a lift. Nothing is claimed for non-Noetherian bases or for
the uniqueness part of the criterion. Its consumer is the complex chart
representer `G34Native.exists_finite_affine_weil_representer`, where the base
is a finite-type complex algebra and FLT's version over finitely generated
`ℤ`-algebras does not apply. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.NoetherianDVRCriterion

universe u

/-- The existence part of the valuative criterion with discrete valuation rings
suffices for universal closedness of a quasi-compact morphism locally of finite
type over a Noetherian affine base.
Source: Grothendieck, EGA II (1961), Thm. 7.3.8 (citation not checked against the text); FLT at 6e837e75
(2026), Thm. `AlgebraicGeometry.universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift`
(the same criterion over finitely generated `ℤ`-algebras; checked against the port). -/
theorem universallyClosed_of_forall_isDiscreteValuationRing_hasLift {B : Type u} [CommRing B]
    [IsNoetherianRing B] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B)) [QuasiCompact f]
    [LocallyOfFiniteType f]
    (H : ∀ (S : ValuativeCommSq f) [IsDiscreteValuationRing S.R], S.commSq.HasLift) :
    UniversallyClosed f :=
  NoetherianDVRCriterionProofs.universallyClosed_of_forall_isDiscreteValuationRing_hasLift_aux f H

#print axioms universallyClosed_of_forall_isDiscreteValuationRing_hasLift

end HodgeLean.Foundations.Library.NoetherianDVRCriterion
