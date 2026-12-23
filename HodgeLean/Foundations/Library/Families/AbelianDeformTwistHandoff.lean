module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffProofs

/-! # Čech comparisons for the second twist

The actual morphism maps and logarithmic derivative use a common marked fibre
and kernel. Transport between the old and new line coordinates is the identity. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct CategoryTheory.MonObj
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformJointLift (wedgeTwist)
open AbelianDeformLine (idealCech IdealCechPullback)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformMorphism (ComparisonMaps MorphismCover)
open AbelianDeformPolarisation (TranslationCocycle)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism
  RosatiCechCoordinates onLeftFactor onRightFactor)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- The target and source comparison maps are pullback on cohomology and
the differential of the marked group endomorphism on invariant tangents.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (Čech twist comparison). -/
theorem generator_twist_comparison_coordinates
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hMon : letI := P.group.grpObjOverMk
      IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
        Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) :
    Nonempty (GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P) :=
  generator_twist_comparison_coordinates_aux π ρ hπ hsmall f j hj F T P hMon

/-- Construct the joint lift's generator and Unit 9 coordinates on the old
marked cover. In those coordinates the logarithmic derivative computed on
the old cover is the signed wedge for every twist cycle.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (Čech twist comparison). -/
theorem exists_compatible_twist_coordinates
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hMon : letI := P.group.grpObjOverMk
      IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
        Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (e : A.Transitions) {L : MarkedSmoothLift f (π : R' →+* R)}
    (B : LiftCover A L) (hB : B.Realizes e)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (C : TranslationCocycle P.fibre P.group g₀)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    ∃ (Q : GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P)
      (T₉ : RosatiCechCoordinates (I := RingHom.ker (π : R' →+* R))
        (C := M.homology 2) (P := (idealCech S.productReduction Kprod).homology 2)
        (Q := (idealCech S.productReduction Kref).homology 2)
        P.U (b : k) D₉.reducedCoproduct (Pj.onH 2) (Pconj.onH 2)),
      ∀ (ξ : CD[f; (π : R' →+* R); K].cycles 1) (δ : M.cycles 2),
        B.RepresentsLogDerivative (fun s => hAff s) g ξ δ →
        T₉.line ((M.homologyπ 2).hom δ) =
          wedgeTwist C.onH (Q.twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) :=
  exists_compatible_twist_coordinates_aux π ρ hπ hsmall f j hj F T P hMon hcomm A hAff e B hB g g₀ hg₀ C G G' hadd₀ hadd D₉
    jLift jConj hjLift b hjConj Pj Pconj

/-- Choose the generator and Unit 9 line coordinates before the retwist.
On the new cover the ideal-complex comparison transports the old
coordinates, and the logarithmic derivative is the signed wedge correction.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (Čech twist comparison). -/
theorem line_logDerivative_twist_coordinates
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hMon : letI := P.group.grpObjOverMk
      IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
        Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (e : A.Transitions) {L : MarkedSmoothLift f (π : R' →+* R)}
    (B : LiftCover A L) (hB : B.Realizes e)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (C : TranslationCocycle P.fibre P.group g₀)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let W := (structureCech P.fibre P.cover).homology 1
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    ∃ (Q : GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P)
      (T₉ : RosatiCechCoordinates (I := RingHom.ker (π : R' →+* R))
        (C := M.homology 2) (P := (idealCech S.productReduction Kprod).homology 2)
        (Q := (idealCech S.productReduction Kref).homology 2)
        P.U (b : k) D₉.reducedCoproduct (Pj.onH 2) (Pconj.onH 2)),
      ∀ (ξ : CD[f; (π : R' →+* R); K].cycles 1) (e' : A.Transitions)
        (_ : e.ChangesBy e' ξ) {L' : MarkedSmoothLift f (π : R' →+* R)}
        (B' : LiftCover A L') (_ : B'.Realizes e')
        (J : M ≅ idealCech L'.reduction B'.cover)
        (_ : B.PreservesIdealSections B' J.hom)
        (δ : (idealCech L'.reduction B'.cover).cycles 2)
        (_ : B'.RepresentsLogDerivative (fun s => hAff s) g ξ δ),
        let M' := idealCech L'.reduction B'.cover
        ∃ new : (M'.homology 2) ≃ₗ[ℤ] (⋀[k]^2 W) ⊗[k] RingHom.ker (π : R' →+* R),
          (∀ x, new ((HomologicalComplex.homologyMap J.hom 2).hom x) = T₉.line x) ∧
          new ((M'.homologyπ 2).hom δ) =
            wedgeTwist C.onH (Q.twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) :=
  line_logDerivative_twist_coordinates_aux π ρ hπ hsmall f j hj F T P hMon hcomm A hAff e B hB g g₀ hg₀ C G G' hadd₀ hadd D₉
    jLift jConj hjLift b hjConj Pj Pconj

#print axioms generator_twist_comparison_coordinates
#print axioms exists_compatible_twist_coordinates
#print axioms line_logDerivative_twist_coordinates

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
