module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorMatchingTwist

/-! # Quadratic generators on small abelian deformations

Choose an abelian deformation carrying a lift of the generator, and preserve
the liftability of that generator under a specified matching twist.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)

local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])

/-- In invariant tangent coordinates, the actual degree-one target comparison
pulls back coherent cohomology and the source comparison differentiates the
closed-fibre map. The endomorphism's quadratic relation acts on both factors.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem quadratic_generator_cech_degreeOne_operators
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] {K : X.left.OrderedAffineCover}
    (F : MorphismCover j.left K K) (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps j.left hj (RingHom.ker (π : R' →+* R)) F) :
    let X₀ := BC[ρ].obj X
    let j₀ := BC[ρ].map j
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let W := (structureCech X₀ K₀).homology 1
    let V := Lie X₀ G₀
    let I := RingHom.ker (π : R' →+* R)
    let E := (W ⊗[k] V) ⊗[k] I
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (eC : C.homology 1 ≃+ E) (eM : M.homology 1 ≃+ E)
      (U : W →ₗ[k] W) (D : V →ₗ[k] V),
      (∀ x : C.homology 1,
        eM ((HomologicalComplex.homologyMap T.target 1).hom x) =
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id (eC x) ∧
        eM ((HomologicalComplex.homologyMap T.source 1).hom x) =
          TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id (eC x)) ∧
      (∀ {J₀ : X₀.left.OrderedAffineCover} (P : CechPullback j₀ K₀ J₀)
        (Q : CechPullback (𝟙 X₀) K₀ J₀) (w : W), P.onH 1 w = Q.onH 1 (U w)) ∧
      (∀ v : V, (tangentPoint X₀ G₀ (D v)).val = (tangentPoint X₀ G₀ v).val ≫ j₀.left) ∧
      (∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
        (∀ w : W, U (U w) = (b : k) • U w + (a : k) • w) ∧
        (∀ v : V, D (D v) = (b : k) • D v + (a : k) • v)) :=
  quadratic_generator_cech_degreeOne_operators_aux π ρ hπ hsmall X j F K₀ hj T

/-- The quadratic relation constrains the defect of the given descent in the
degree-one comparison. Composition acts by the sum of pullback and differential,
and pointwise addition acts by the integer coefficient of the generator.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem quadratic_generator_cech_defect_relation
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] (a b : ℤ)
    (hquad : j ≫ j = j ^ b * (𝟙 X) ^ a)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
    (T : ComparisonMaps j.left hj (RingHom.ker (π : R' →+* R)) F) :
    let X₀ := BC[ρ].obj X
    let j₀ := BC[ρ].map j
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let W := (structureCech X₀ K₀).homology 1
    let V := Lie X₀ G₀
    let I := RingHom.ker (π : R' →+* R)
    let E := (W ⊗[k] V) ⊗[k] I
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (eC : C.homology 1 ≃+ E) (eM : M.homology 1 ≃+ E)
      (U : W →ₗ[k] W) (D : V →ₗ[k] V),
      (∀ x : C.homology 1,
        eM ((HomologicalComplex.homologyMap T.target 1).hom x) =
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id (eC x) ∧
        eM ((HomologicalComplex.homologyMap T.source 1).hom x) =
          TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id (eC x)) ∧
      (∀ {J₀ : X₀.left.OrderedAffineCover} (P : CechPullback j₀ K₀ J₀)
        (Q : CechPullback (𝟙 X₀) K₀ J₀) (w : W), P.onH 1 w = Q.onH 1 (U w)) ∧
      (∀ v : V, (tangentPoint X₀ G₀ (D v)).val = (tangentPoint X₀ G₀ v).val ≫ j₀.left) ∧
      (∀ a b : ℤ, j ≫ j = j ^ b * (𝟙 X) ^ a →
        (∀ w : W, U (U w) = (b : k) • U w + (a : k) • w) ∧
        (∀ v : V, D (D v) = (b : k) • D v + (a : k) • v)) ∧
      (∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
        m.RepresentsDefect e e ((M.iCycles 1).hom z) →
          let o := eM ((M.homologyπ 1).hom z)
          TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id o +
            TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id o = (b : k) • o) :=
  quadratic_generator_cech_defect_relation_aux π ρ hπ hsmall X j a b hquad F A e he L hL K₀ hj T

/-- For a group endomorphism satisfying a split quadratic with distinct roots,
there is a retwist of the given marked smooth proper abelian deformation
on which the degree-one obstruction vanishes. The result retains the twist representative
and a realizing marked lift with a reducing morphism.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem quadratic_generator_obstruction_eq_zero_after_twist
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (j : X ⟶ X) [IsMonHom j] (a b : ℤ)
    (hquad : j ≫ j = j ^ b * (𝟙 X) ^ a)
    (leftRoot rightRoot : k) (hne : leftRoot ≠ rightRoot) (htrace : leftRoot + rightRoot = (b : k))
    (hnorm : leftRoot * rightRoot = -(a : k))
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L) :
    let C := CD[X.hom; (π : R' →+* R); K]
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∃ (ξ : C.cycles 1) (e' : A.Transitions) (L' : MarkedSmoothLift X.hom (π : R' →+* R)),
      e.ChangesBy e' ξ ∧ e'.IsCocycle ∧ e'.Realizes L' ∧ IsProper L'.g ∧
      (∃ (m : LocalMaps j.left F A A) (z : M.cycles 1),
        m.RepresentsDefect e' e' ((M.iCycles 1).hom z) ∧ (M.homologyπ 1).hom z = 0) ∧
      Nonempty (MarkedMorphism j.left L' L') :=
  quadratic_generator_obstruction_eq_zero_after_twist_aux π ρ hπ hsmall X j a b hquad leftRoot rightRoot hne htrace hnorm F A e he L hL

#print axioms quadratic_generator_cech_degreeOne_operators
#print axioms quadratic_generator_cech_defect_relation
#print axioms quadratic_generator_obstruction_eq_zero_after_twist

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
