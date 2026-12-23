module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ProperGlobalFunctions
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionMaps
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Actual structure functions on a constant projective curve family

Flat base change of global sections identifies the structure-module coefficient map.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
open Families
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual coefficient map on global sections of an integral projective complex curve is invertible. -/
theorem projective_global_appTop_isIso (C : Over (Spec ↧ℂ)) [IsIntegral C.left]
    [IsProjective C.hom] : IsIso C.hom.appTop := by
  have h := universallyClosed_global_coefficients_bijective C.hom
  haveI : IsIso ((Scheme.ΓSpecIso ↧ℂ).inv ≫ C.hom.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso ↧ℂ).inv C.hom.appTop

/-- Actual functions on an affine parameter open are the functions on its constant curve family. -/
theorem projectiveProduct_app_isIso (C T : Over (Spec ↧ℂ)) [IsIntegral C.left]
    [IsProjective C.hom] (U : T.left.affineOpens) :
    IsIso ((pullback.snd C.hom T.hom).app U.1) := by
  letI : CompactSpace C.left := (quasiCompact_iff_compactSpace C.hom).mp inferInstance
  letI : QuasiSeparatedSpace C.left := quasiSeparatedSpace_of_quasiSeparated C.hom
  let H := IsPullback.of_hasPullback C.hom T.hom
  have hC : (⊤ : C.left.Opens) ≤ C.hom ⁻¹ᵁ (⊤ : (Spec ↧ℂ).Opens) := by simp
  have hT : U.1 ≤ T.hom ⁻¹ᵁ (⊤ : (Spec ↧ℂ).Opens) := by simp
  have hY : (pullback.snd C.hom T.hom) ⁻¹ᵁ U.1 =
      (pullback.fst C.hom T.hom) ⁻¹ᵁ ⊤ ⊓ (pullback.snd C.hom T.hom) ⁻¹ᵁ U.1 := by simp
  haveI : IsIso (C.hom.appLE ⊤ ⊤ hC) := by
    simpa only [Scheme.Hom.appLE, Scheme.Hom.preimage_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id] using projective_global_appTop_isIso C
  have hp := (isIso_pushoutSection_iff H hT hC hY).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hT hC hY
      (isAffineOpen_top _) U.2 isCompact_univ isQuasiSeparated_univ)
  have hi := hp.isIso_inr_of_isIso
  simpa only [Scheme.Hom.appLE, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id] using hi

/-- The actual structure module of the parameter is the pushforward of the constant curve structure module. -/
theorem projectiveProduct_pushforwardUnit_isIso (C T : Over (Spec ↧ℂ)) [IsIntegral C.left]
    [IsProjective C.hom] : IsIso (pushforwardUnit (pullback.snd C.hom T.hom)) := by
  apply module_isIso_of_affine_app
  intro U
  change Function.Bijective ((pullback.snd C.hom T.hom).app U.1)
  exact (ConcreteCategory.isIso_iff_bijective _).mp (projectiveProduct_app_isIso C T U)

end HodgeLean.Foundations.Curves.Picard.LineBundles
