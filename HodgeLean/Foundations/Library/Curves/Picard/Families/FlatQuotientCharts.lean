module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.Defs
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

/-! # Flat quotient algebras on divisor charts
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem flat_quotient_on_chart {X S : Scheme} (p : X ⟶ S)
    (I : X.IdealSheafData) [Flat (I.subschemeι ≫ p)]
    (W : S.affineOpens) (U : X.affineOpens) (hUW : U.1 ≤ p ⁻¹ᵁ W.1) :
    letI := (p.appLE W.1 U.1 hUW).hom.toAlgebra
    Module.Flat Γ(S, W.1) (Γ(X, U.1) ⧸ I.ideal U) := by
  let ρ := p.appLE W.1 U.1 hUW
  letI := ρ.hom.toAlgebra
  have hle : I.subschemeι ⁻¹ᵁ U.1 ≤ (I.subschemeι ≫ p) ⁻¹ᵁ W.1 :=
    I.subschemeι.preimage_mono hUW
  have hcomp : ρ ≫ I.subschemeι.app U.1 =
      (I.subschemeι ≫ p).appLE W.1 (I.subschemeι ⁻¹ᵁ U.1) hle := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hf : ((I.subschemeι.app U.1).hom.comp ρ.hom).Flat := by
    change (ρ ≫ I.subschemeι.app U.1).hom.Flat
    rw [hcomp]
    exact (I.subschemeι ≫ p).flat_appLE W.2 (U.2.preimage I.subschemeι) hle
  rw [I.subschemeι_app U, CommRingCat.hom_comp, RingHom.comp_assoc] at hf
  rw [← RingHom.flat_algebraMap_iff]
  change ((Ideal.Quotient.mk (I.ideal U)).comp ρ.hom).Flat
  exact (RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso (I.subschemeObjIso U).inv)).mp hf

theorem flat_projection_of_quotient_charts {X S : Scheme} (p : X ⟶ S)
    (I : X.IdealSheafData)
    (h : ∀ x : I.subscheme, ∃ (W : S.affineOpens) (U : X.affineOpens),
      I.subschemeι x ∈ U.1 ∧ ∃ hUW : U.1 ≤ p ⁻¹ᵁ W.1,
        letI := (p.appLE W.1 U.1 hUW).hom.toAlgebra
        Module.Flat Γ(S, W.1) (Γ(X, U.1) ⧸ I.ideal U)) :
    Flat (I.subschemeι ≫ p) := by
  letI : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  letI : IsZariskiLocalAtTarget @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
  letI : MorphismProperty.RespectsRight (@Flat) @IsOpenImmersion := {
    postcomp := fun i hi f hf => by
      haveI : IsOpenImmersion i := hi
      haveI : Flat f := hf
      exact Flat.comp f i }
  apply (IsZariskiLocalAtSource.iff_exists_resLE (P := @Flat)
    (f := I.subschemeι ≫ p)).mpr
  intro x
  obtain ⟨W, U, hxU, hUW, hflat⟩ := h x
  let V := I.subschemeι ⁻¹ᵁ U.1
  have hVW : V ≤ (I.subschemeι ≫ p) ⁻¹ᵁ W.1 := I.subschemeι.preimage_mono hUW
  refine ⟨W.1, V, hxU, hVW, ?_⟩
  haveI : IsAffine W.1.toScheme := W.2
  haveI : IsAffine V.toScheme := U.2.preimage I.subschemeι
  let ρ := p.appLE W.1 U.1 hUW
  letI := ρ.hom.toAlgebra
  have hq : ((Ideal.Quotient.mk (I.ideal U)).comp ρ.hom).Flat := by
    change (algebraMap Γ(S, W.1) (Γ(X, U.1) ⧸ I.ideal U)).Flat
    exact (RingHom.flat_algebraMap_iff).mpr hflat
  have hf : ((I.subschemeι.app U.1).hom.comp ρ.hom).Flat := by
    rw [I.subschemeι_app U, CommRingCat.hom_comp, RingHom.comp_assoc]
    exact hq.comp (.of_bijective (ConcreteCategory.bijective_of_isIso (I.subschemeObjIso U).inv))
  have hcomp : ρ ≫ I.subschemeι.app U.1 =
      (I.subschemeι ≫ p).appLE W.1 V hVW := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hc : ((I.subschemeι ≫ p).appLE W.1 V hVW).hom.Flat := by
    rw [← hcomp, CommRingCat.hom_comp]
    exact hf
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso (I.subschemeι ≫ p) W.1 V hVW)).mpr hc

end HodgeLean.Foundations.Curves.Picard.Families
