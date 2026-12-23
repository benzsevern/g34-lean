module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison
import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesCupLineSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistLineSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalization
import Mathlib.AlgebraicGeometry.Group.Abelian

/-! Proofs for the marked-cover coordinate comparisons. -/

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
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

theorem generator_twist_comparison_coordinates_aux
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
    Nonempty (GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P) := by
  have : IsProper P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) P.square ‹IsProper f›
  have : GeometricallyIntegral P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) P.square ‹GeometricallyIntegral f›
  have : IsProper (Over.mk P.fibre.hom).hom := ‹IsProper P.fibre.hom›
  have : GeometricallyIntegral (Over.mk P.fibre.hom).hom := ‹GeometricallyIntegral P.fibre.hom›
  have hcomm : letI := P.group.grpObjOverMk; IsCommMonObj (Over.mk P.fibre.hom) :=
    letI := P.group.grpObjOverMk
    isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk P.fibre.hom)
  obtain ⟨U, hU, ε, hunit⟩ :=
    AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.exists_affineOpenOver_unit
      (fibreGroup[P.fibre, P.group, hcomm])
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
  have : LocallyOfFiniteType (fibreGroup[P.fibre, P.group, hcomm]).X.hom :=
    inferInstanceAs (LocallyOfFiniteType P.fibre.hom)
  have : Algebra.FiniteType k Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U) :=
    ((fibreGroup[P.fibre, P.group, hcomm]).X.hom.finiteType_appLE (isAffineOpen_top _) hU
      le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨coordinates⟩ :=
    AbelianDeformUnpolarized.exists_augmentation_derivation_tensorCoordinates
      (I := RingHom.ker (π : R' →+* R)) ε
  obtain ⟨τ, hτ⟩ :=
    AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps.exists_isCoefficientDifferential_of_isMonHom
      (fibreGroup[P.fibre, P.group, hcomm]) (Over.homMk P.generator.left (Over.w P.generator))
      (hm₀ := hMon) hU ε hunit coordinates
  obtain ⟨c, hc⟩ :=
    AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps.exists_coefficients_iso_lie_rTensor
      P.fibre P.group hcomm P.generator P.D P.D_on_points hU ε hunit coordinates
  exact AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps.nonempty_generatorTwistCoordinates_of_isCoefficientDifferential
    π ρ hπ hsmall f j hj F T P hcomm hU ε hunit coordinates τ hτ c (hc τ hτ)

theorem exists_compatible_twist_coordinates_aux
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
          wedgeTwist C.onH (Q.twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) := by
  intros
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  obtain ⟨T₉, hline⟩ := exists_rosatiCechCoordinates_markedTwist_cupLine
    π ρ hπ hsmall f j hj P hcomm A B G G' hadd₀ hadd D₉ jLift jConj hjLift b hjConj Pj Pconj
  obtain ⟨Q, htwist⟩ :=
    AbelianDeformUnpolarized.AbelianDeformTwistNormalization.exists_generatorTwistCoordinates_translationNormalized
      π ρ hπ hsmall f j hj F T P hMon
  exact ⟨Q, T₉, line_logDerivative_eq_wedgeTwist π ρ hπ hsmall f j P A hAff B g g₀ hg₀ C
    T₉.line.toLinearMap hline Q.twist
    (fun x v a ζ h => htwist x v a ζ (fun t W hW y z d _ => h t W hW y z d))⟩

set_option maxHeartbeats 400000 in
theorem line_logDerivative_twist_coordinates_aux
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
            wedgeTwist C.onH (Q.twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) := by
  intros
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  let M := idealCech L.reduction B.cover
  obtain ⟨T₉, hline⟩ := exists_rosatiCechCoordinates_markedTwist_cupLine
    π ρ hπ hsmall f j hj P hcomm A B G G' hadd₀ hadd D₉ jLift jConj hjLift b hjConj Pj Pconj
  obtain ⟨Q, htwist⟩ :=
    AbelianDeformUnpolarized.AbelianDeformTwistNormalization.exists_generatorTwistCoordinates_translationNormalized
      π ρ hπ hsmall f j hj F T P hMon
  refine ⟨Q, T₉, ?_⟩
  intro ξ _ _ L' B' _ J hJ δ hrep M'
  have htransport : B.RepresentsLogDerivative (fun s => hAff s) g ξ
      ((HomologicalComplex.cyclesMap J.inv 2).hom δ) := by
    have hcycle : (M.iCycles 2).hom ((HomologicalComplex.cyclesMap J.inv 2).hom δ) =
        (J.inv.f 2).hom ((M'.iCycles 2).hom δ) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i J.inv 2) δ
    have hcomp : J.inv.f 2 ≫ J.hom.f 2 = 𝟙 (M'.X 2) := by
      rw [← HomologicalComplex.comp_f, J.inv_hom_id, HomologicalComplex.id_f]
    have hcochain : (J.hom.f 2).hom
        ((M.iCycles 2).hom ((HomologicalComplex.cyclesMap J.inv 2).hom δ)) =
        (M'.iCycles 2).hom δ :=
      (congrArg (J.hom.f 2).hom hcycle).trans
        (ConcreteCategory.congr_hom hcomp ((M'.iCycles 2).hom δ))
    intro s
    have hsections := hJ 2 s ((M.iCycles 2).hom ((HomologicalComplex.cyclesMap J.inv 2).hom δ))
    rw [hcochain] at hsections
    exact hsections.symm.trans (hrep s)
  have hnat : (HomologicalComplex.homologyMap J.inv 2).hom ((M'.homologyπ 2).hom δ) =
      (M.homologyπ 2).hom ((HomologicalComplex.cyclesMap J.inv 2).hom δ) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality J.inv 2) δ
  refine ⟨(HomologicalComplex.homologyMapIso J 2).toLinearEquiv.symm.trans T₉.line,
    fun x => congrArg T₉.line
      ((HomologicalComplex.homologyMapIso J 2).toLinearEquiv.symm_apply_apply x), ?_⟩
  exact (congrArg T₉.line hnat).trans
    (line_logDerivative_eq_wedgeTwist π ρ hπ hsmall f j P A hAff B g g₀ hg₀ C
      T₉.line.toLinearMap hline Q.twist
      (fun x v a ζ h => htwist x v a ζ (fun t W hW y z d _ => h t W hW y z d))
      ξ ((HomologicalComplex.cyclesMap J.inv 2).hom δ) htransport)

#print axioms generator_twist_comparison_coordinates_aux
#print axioms exists_compatible_twist_coordinates_aux
#print axioms line_logDerivative_twist_coordinates_aux
end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
