module

public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftProofs

/-! # Joint lifts of a quadratic generator and a polarising line

In the closed-fibre coordinates, matching twists cover the mixed wedge by
the logarithmic derivative of the line. For a polarised abelian scheme
with a quadratic generator, the joint witness carries the multiplication,
generator and prescribed line on one marked small extension. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformJointLift

open AbelianDeformGluing (MarkedSmoothLift LiftAtlas derivationCech)
open AbelianDeformMorphism (MarkedMorphism MorphismCover ComparisonMaps)
open AbelianDeformRosati (mixedWedge onLeftFactor onRightFactor)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

/-- The matching-character directions can cancel every mixed line obstruction.
The sign is that of Unit 6, where the correction is added to the old class.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (mixed wedge calculation). -/
theorem exists_matching_twist_killing_line_obstruction
    {k W V I : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] [AddCommGroup I] [Module k I]
    (U : W →ₗ[k] W) (D : V →ₗ[k] V) (κ : V ≃ₗ[k] W)
    (leftRoot rightRoot : k)
    (hκ : ∀ v, U (κ v) = (leftRoot + rightRoot) • κ v - κ (D v))
    (o : (⋀[k]^2 W) ⊗[k] I) (ho : o ∈ mixedWedge U leftRoot rightRoot) :
    ∃ ξ : (W ⊗[k] V) ⊗[k] I,
      TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id ξ =
        TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id ξ ∧
      o + wedgeTwist κ.toLinearMap ξ = 0 :=
  exists_matching_twist_killing_line_obstruction_aux U D κ leftRoot rightRoot hκ o ho

/-- On a proper marked lift that carries the generator, some retwist of the
descent cocycle has equal target and source comparison images, and its marked
lift carries an invertible sheaf reducing to the prescribed ample line.
The retwist cancels the mixed-wedge line obstruction in the closed-fibre
coordinates, and the matching comparison keeps the generator liftable.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (matching retwist of the line). -/
theorem exists_matching_retwist_with_line_lift
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f)
    (j jConj : Over.mk f ⟶ Over.mk f)
    (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ) (hdisc : b ^ 2 + 4 * a ≠ 0)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L)))
    {K : X.OrderedAffineCover} (F : MorphismCover j.left K K)
    (T : ComparisonMaps j.left
      ((Category.assoc j.left f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) (Over.w j))) (RingHom.ker (π : R' →+* R)) F)
    (A : LiftAtlas (π : R' →+* R) f K) (e : A.Transitions) (he : e.IsCocycle)
    (L₁ : MarkedSmoothLift f (π : R' →+* R)) (hL₁ : e.Realizes L₁)
    (g : Scheme.Modules.UnitCocycle K.U) (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (hp₁ : IsProper L₁.g)
    (φ : MarkedMorphism j.left L₁ L₁) :
    let C := derivationCech (f ≫ σ[(π : R' →+* R)]) (RingHom.ker (π : R' →+* R)) K
    ∃ (ξ : C.cycles 1) (e' : A.Transitions) (L₂ : MarkedSmoothLift f (π : R' →+* R)),
      e.ChangesBy e' ξ ∧ e'.IsCocycle ∧ e'.Realizes L₂ ∧
      (HomologicalComplex.homologyMap T.target 1).hom ((C.homologyπ 1).hom ξ) =
        (HomologicalComplex.homologyMap T.source 1).hom ((C.homologyπ 1).hom ξ) ∧
      ∃ M : L₂.Y.Modules, Scheme.Modules.IsInvertible M ∧
        Nonempty ((Scheme.Modules.pullback L₂.reduction).obj M ≅ L) :=
  exists_matching_retwist_with_line_lift_aux π hπ hres hsmall f G hcomm hA L hL hAmp j jConj hj
    a b hdisc hquad hconj hRosati F T A e he L₁ hL₁ g hg hp₁ φ

/-- Over a small complex Artinian extension, a quadratic generator and a
prescribed ample line lift along a single marked smooth proper deformation.
The lifting data use the generator, its quadratic relation and the Rosati
comparison of the two pullbacks of the Mumford bundle.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (joint lift). -/
theorem exists_group_generator_line_lift_of_smallExtension
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    [CommRing R] [Nontrivial R] [Algebra ℂ R'] [Algebra ℂ R]
    (π : R' →ₐ[ℂ] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L f)
    (j jConj : Over.mk f ⟶ Over.mk f)
    (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ) (hdisc : b ^ 2 + 4 * a ≠ 0)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L))) :
    let σ := Spec.map (CommRingCat.ofHom (π : R' →+* R))
    ∃ A : MarkedSmoothLift f (π : R' →+* R), IsProper A.g ∧
      ∃ (G' : RelativeGroupLaw R' A.g)
        (_ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
          (G.mul t P Q).1 ≫ A.reduction =
            (G'.mul (t ≫ σ)
              ⟨P.1 ≫ A.reduction, by rw [Category.assoc, A.pullback.w, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ A.reduction, by rw [Category.assoc, A.pullback.w, ← Category.assoc, Q.2]⟩).1)
        (_ : MarkedMorphism j.left A A) (L' : A.Y.Modules),
        Scheme.Modules.IsInvertible L' ∧
          Nonempty ((Scheme.Modules.pullback A.reduction).obj L' ≅ L) :=
  exists_group_generator_line_lift_of_smallExtension_aux
    π hπ hres hsmall f G hcomm hA L hL hAmp j jConj hj a b hdisc hquad hconj hRosati

#print axioms exists_matching_twist_killing_line_obstruction
#print axioms exists_matching_retwist_with_line_lift
#print axioms exists_group_generator_line_lift_of_smallExtension

end HodgeLean.Foundations.Library.Families.AbelianDeformJointLift
