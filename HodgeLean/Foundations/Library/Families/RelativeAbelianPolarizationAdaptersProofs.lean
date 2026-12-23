module

public import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroGroupCut
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing

/-! # Proof targets for the affine polarization adapters -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra AlgebraicGeometry.RelPicard
open HodgeLean.Foundations.Program (RelativeAbelianScheme)
open HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)
open scoped CategoryTheory.MonObj

universe u
namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdapters

public theorem affine_cube_of_relative_cube_aux {B : Type u} [CommRing B] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of B)} (G : RelativeGroupLaw B f)
    (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (M : A.Modules) (hM : M.IsInvertible)
    {Y : Scheme.{u}} (s : Y ⟶ Spec (CommRingCat.of B)) (a b c : SchemeHomOver s f) :
    let P (z : SchemeHomOver s f) := (Scheme.Modules.pullback z.1).obj M
    Nonempty (((P (G.mul s (G.mul s a b) c) ⊗ P a) ⊗ (P b ⊗ P c)) ≅
      ((P (G.mul s a b) ⊗ P (G.mul s a c)) ⊗ (P (G.mul s b c) ⊗ P (G.one s)))) := by
  letI := G.grpObjOverMk
  let Arel : RelativeAbelianScheme (Spec (CommRingCat.of B)) :=
    { total := Over.mk f
      smooth := hA.smooth
      proper := hA.proper
      group := G.grpObjOverMk
      commutative := G.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hc
      geometricallyIntegral := hA.geometricallyIntegral_of_commRing }
  let liftPoint := fun z : SchemeHomOver s f => schemeHomOverToOverHom z
  have hmul (x y : SchemeHomOver s f) : liftPoint x * liftPoint y = liftPoint (G.mul s x y) := by
    apply (overHomEquivSchemeHomOver (Over.mk s) f).injective
    exact G.overHomEquivSchemeHomOver_mul (Over.mk s) (liftPoint x) (liftPoint y)
  have hone : (1 : Over.mk s ⟶ Over.mk f) = liftPoint (G.one s) := by
    apply (overHomEquivSchemeHomOver (Over.mk s) f).injective
    exact G.overHomToSchemeHomOver_one s
  let P (z : Over.mk s ⟶ Over.mk f) := (Scheme.Modules.pullback z.left).obj M
  have hcube : Nonempty
      (((P ((liftPoint a * liftPoint b) * liftPoint c) ⊗ P (liftPoint a)) ⊗
        (P (liftPoint b) ⊗ P (liftPoint c))) ≅
      ((P (liftPoint a * liftPoint b) ⊗ P (liftPoint a * liftPoint c)) ⊗
        (P (liftPoint b * liftPoint c) ⊗ P 1))) :=
    relative_cube Arel M hM (Over.mk s) (liftPoint a) (liftPoint b) (liftPoint c)
  simp only [hmul, hone] at hcube
  simpa only [P, liftPoint, schemeHomOverToOverHom_left] using hcube

public theorem affine_square_of_relative_square_aux {B : Type u} [CommRing B] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of B)} (G : RelativeGroupLaw B f)
    (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle B f)
    (M : A.Modules) (hM : M.IsInvertible)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of B)) (x y : SchemeHomOver t f) :
    let P := (Scheme.Modules.pullback (pullback.fst f t)).obj M
    let E (z : SchemeHomOver t f) := (Scheme.Modules.pullback (G.mulRight t z)).obj M
    Scheme.Modules.LocallyIsoOver (pullback.snd f t) (E (G.mul t x y) ⊗ P) (E x ⊗ E y) := by
  letI := G.grpObjOverMk
  let Arel : RelativeAbelianScheme (Spec (CommRingCat.of B)) :=
    { total := Over.mk f
      smooth := hA.smooth
      proper := hA.proper
      group := G.grpObjOverMk
      commutative := G.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hc
      geometricallyIntegral := hA.geometricallyIntegral_of_commRing }
  let liftPoint := fun z : SchemeHomOver t f => schemeHomOverToOverHom z
  have hmul : liftPoint x * liftPoint y = liftPoint (G.mul t x y) := by
    apply (overHomEquivSchemeHomOver (Over.mk t) f).injective
    exact G.overHomEquivSchemeHomOver_mul (Over.mk t) (liftPoint x) (liftPoint y)
  have htranslate (z : SchemeHomOver t f) : translateAlong (liftPoint z) = G.mulRight t z := by
    let v := pullback.snd f t ≫ t
    let a : Over.mk v ⟶ Over.mk f := schemeHomOverToOverHom (G.fstPoint t)
    let b : Over.mk v ⟶ Over.mk f := schemeHomOverToOverHom (G.sndPoint t z)
    exact congrArg Subtype.val (G.overHomToSchemeHomOver_mul v a b)
  have hs := relative_square Arel M hM (Over.mk t) (liftPoint x) (liftPoint y)
  change Scheme.Modules.LocallyIsoOver (pullback.snd f t)
    ((Scheme.Modules.pullback (translateAlong (liftPoint x * liftPoint y))).obj M ⊗
      (Scheme.Modules.pullback (pullback.fst f t)).obj M)
    ((Scheme.Modules.pullback (translateAlong (liftPoint x))).obj M ⊗
      (Scheme.Modules.pullback (translateAlong (liftPoint y))).obj M) at hs
  rw [hmul, htranslate, htranslate, htranslate] at hs
  exact hs

#print axioms affine_cube_of_relative_cube_aux
#print axioms affine_square_of_relative_square_aux

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdapters
