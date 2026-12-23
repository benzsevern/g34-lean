module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism

/-! Body of the matching-twist step for a zero morphism obstruction.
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

theorem quadratic_generator_obstruction_eq_zero_of_matching_twist_aux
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
    Nonempty (MarkedMorphism j L' L') := by
  obtain ⟨z', hz', _, hclass⟩ :=
    morphism_lift_obstruction_twist π hπ hI f f j hj F A A he he m ξ ξ hξ hξ z hz T
  have hz'₀ : (CM[f; π; j; F].homologyπ 1).hom z' = 0 := by
    rw [hclass, hmatch, sub_self, add_zero, hz₀]
  obtain ⟨_, o, ho, lifts⟩ :=
    morphism_lift_obstruction_eq_zero_iff π hπ hI f f j hj F A A e' e' he' he' L' L' hL' hL'
  exact ⟨⟨z', hz', hz'₀⟩, lifts.mp (((ho m).2 z' hz').symm.trans hz'₀)⟩

#print axioms quadratic_generator_obstruction_eq_zero_of_matching_twist_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
