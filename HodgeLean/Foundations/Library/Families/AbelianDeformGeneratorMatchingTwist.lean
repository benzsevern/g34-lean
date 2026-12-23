module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorMatchingTwistProofs

/-! A matching twist keeps a zero morphism obstruction zero.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- Once an endomorphism has zero obstruction, a specified retwist whose two
comparison images agree preserves a zero representative and supplies a
reducing morphism on the specified retwisted marked lift.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem quadratic_generator_obstruction_eq_zero_of_matching_twist
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (A : LiftAtlas π f K) {e e' : A.Transitions} (he : e.IsCocycle) (he' : e'.IsCocycle)
    (L' : MarkedSmoothLift f π) (hL' : e'.Realizes L')
    (ξ : CD[f; π; K].cycles 1) (hξ : e.ChangesBy e' ξ)
    (m : LocalMaps j F A A) (z : CM[f; π; j; F].cycles 1)
    (hz : m.RepresentsDefect e e ((CM[f; π; j; F].iCycles 1).hom z))
    (hz₀ : (CM[f; π; j; F].homologyπ 1).hom z = 0)
    (T : ComparisonMaps j ((Category.assoc j f σ[π]).symm.trans (congrArg (· ≫ σ[π]) hj))
      (RingHom.ker π) F)
    (hmatch :
      (HomologicalComplex.homologyMap T.target 1).hom ((CD[f; π; K].homologyπ 1).hom ξ) =
      (HomologicalComplex.homologyMap T.source 1).hom ((CD[f; π; K].homologyπ 1).hom ξ)) :
    (∃ z' : CM[f; π; j; F].cycles 1,
      m.RepresentsDefect e' e' ((CM[f; π; j; F].iCycles 1).hom z') ∧
      (CM[f; π; j; F].homologyπ 1).hom z' = 0) ∧
    Nonempty (MarkedMorphism j L' L') :=
  quadratic_generator_obstruction_eq_zero_of_matching_twist_aux π hπ hI f j hj F A he he' L' hL' ξ hξ m z hz hz₀ T hmatch

#print axioms quadratic_generator_obstruction_eq_zero_of_matching_twist

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
