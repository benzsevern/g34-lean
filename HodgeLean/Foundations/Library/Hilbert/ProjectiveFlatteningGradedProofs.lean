module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs
import HodgeLean.Ported.Hironaka.Algebra.Proj.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios

/-! # Homogeneous equations on projective space over an affine Noetherian base -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedProofs

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial TopologicalSpace HomogeneousLocalization
open Scheme.Modules.GlueOfCocycle

section ChartKernel

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt testAt_congr testAt_mul mem_J_homogeneous J_xMul_stable)

variable {R : Type} [CommRing R]

set_option hygiene false in
local notation "𝒜[" n "]" => homogeneousSubmodule (Fin (n + 1)) R
local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

private theorem testAt_zero {n d : ℕ} (J : (Proj (𝒜[n])).IdealSheafData)
    (i : Fin (n + 1)) : testAt J.subschemeι d i (0 : 𝒜[n] d) = 0 := by
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection R n d 0 i) = 0
  rw [ProjSpace.homogeneousRatioSection_zero, map_zero]

private theorem testAt_add {n d : ℕ} (J : (Proj (𝒜[n])).IdealSheafData)
    (i : Fin (n + 1)) (a b : 𝒜[n] d) :
    testAt J.subschemeι d i (a + b) =
      testAt J.subschemeι d i a + testAt J.subschemeι d i b := by
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection R n d (a + b) i) = _
  rw [ProjSpace.homogeneousRatioSection_add, map_add]
  rfl

private def presentationIdeal {n : ℕ} (J : (Proj (𝒜[n])).IdealSheafData) :
    Ideal (MvPolynomial (Fin (n + 1)) R) where
  carrier := {a | a ∈ chartKernel J.subschemeι}
  zero_mem' := (chartKernel J.subschemeι).zero_mem
  add_mem' := (chartKernel J.subschemeι).add_mem
  smul_mem' := by
    intro f a ha
    change f * a ∈ chartKernel J.subschemeι
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (chartKernel J.subschemeι).smul_mem c ha
    | add p q hp hq =>
      rw [add_mul]
      exact (chartKernel J.subschemeι).add_mem hp hq
    | mul_X p i hp =>
      have h := J_xMul_stable J.subschemeι i (p * a) hp
      change X i * (p * a) ∈ chartKernel J.subschemeι at h
      have heq : (p * X i) * a = X i * (p * a) := by ac_rfl
      rw [heq]
      exact h

private theorem presentationIdeal_homogeneous {n : ℕ}
    (J : (Proj (𝒜[n])).IdealSheafData) :
    (presentationIdeal J).IsHomogeneous 𝒜[n] := by
  intro d a ha
  apply (mem_J_homogeneous J.subschemeι (DirectSum.decompose 𝒜[n] a d).2).mpr
  change a ∈ chartKernel J.subschemeι at ha
  refine Submodule.iSup_induction
    (motive := fun q => ∀ i, testAt J.subschemeι d i (DirectSum.decompose 𝒜[n] q d) = 0)
    _ ha (fun e q hq i => ?_) (fun i => ?_) (fun a b ha hb i => ?_)
  · obtain ⟨⟨q, hq⟩, htest, rfl⟩ := hq
    rcases eq_or_ne e d with rfl | hed
    · exact (testAt_congr J.subschemeι rfl i (DirectSum.decompose 𝒜[n] q e).2 hq
        (DirectSum.decompose_of_mem_same 𝒜[n] hq)).trans (htest i)
    · exact (testAt_congr J.subschemeι rfl i (DirectSum.decompose 𝒜[n] q d).2
        (Submodule.zero_mem _) (DirectSum.decompose_of_mem_ne 𝒜[n] hq hed)).trans
        (testAt_zero J i)
  · rw [DirectSum.decompose_zero, DFinsupp.zero_apply]
    exact testAt_zero J i
  · rw [DirectSum.decompose_add, DFinsupp.add_apply, testAt_add, ha i, hb i, add_zero]

private theorem ratio_coordinate_pow {n : ℕ} (i j : Fin (n + 1)) (k : ℕ) :
    ProjSpace.homogeneousRatioSection R n k
      ⟨X i ^ k, isHomogeneous_X_pow i k⟩ j =
      ProjSpace.coordinateRatioSection R n j i ^ k := by
  unfold ProjSpace.homogeneousRatioSection ProjSpace.coordinateRatioSection
  rw [← map_pow]
  apply congrArg (Proj.awayToSection 𝒜[n] (X j)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow, ProjSpace.ratio, Away.val_mk, Away.val_mk,
    Localization.mk_pow]
  congr 1
  ext : 1
  simp only [pow_one, SubmonoidClass.coe_pow]

private theorem testAt_coordinate_pow_mul {n d : ℕ}
    (J : (Proj (𝒜[n])).IdealSheafData)
    (a : 𝒜[n] d) (i j : Fin (n + 1)) (k : ℕ)
    (h : X i ^ k * a.val ∈ 𝒜[n] (k + d)) :
    testAt J.subschemeι (k + d) j ⟨X i ^ k * a.val, h⟩ =
      J.subschemeι.app _ (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt J.subschemeι d j a := by
  have hmul := testAt_mul J.subschemeι d k j a
    (⟨X i ^ k, isHomogeneous_X_pow i k⟩ : 𝒜[n] k) h
  have hratio := congrArg (J.subschemeι.app (ProjSpace.standardOpen R n j))
    (ratio_coordinate_pow i j k)
  rw [map_pow] at hratio
  exact hmul.trans (congrArg (· * testAt J.subschemeι d j a) hratio)

private theorem testAt_annihilate_on_charts {n d : ℕ}
    (J : (Proj (𝒜[n])).IdealSheafData)
    (a : 𝒜[n] d) (i : Fin (n + 1)) (hi : testAt J.subschemeι d i a = 0) :
    ∃ k : ℕ, ∀ j : Fin (n + 1),
      J.subschemeι.app _ (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt J.subschemeι d j a = 0 := by
  classical
  let ι := J.subschemeι
  let U := ProjSpace.standardOpen R n
  have localPower (j : Fin (n + 1)) :
      ∃ k : ℕ, ι.app (U j) (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt ι d j a = 0 := by
    let t := ι.app (U j) (ProjSpace.coordinateRatioSection R n j i)
    have hopen : J.subscheme.basicOpen t = ι ⁻¹ᵁ (U j ⊓ U i) := by
      exact (Scheme.preimage_basicOpen ι (ProjSpace.coordinateRatioSection R n j i)).symm.trans
        (congrArg (fun W => ι ⁻¹ᵁ W) (ProjSpace.coordinateRatioSection_basicOpen R n j i))
    have hj : IsAffineOpen (U j) :=
      Proj.isAffineOpen_basicOpen 𝒜[n] _ (ProjSpace.X_mem_one R n j) Nat.one_pos
    haveI := (hj.preimage ι).isLocalization_basicOpen t
    have hz : algebraMap Γ(J.subscheme, ι ⁻¹ᵁ U j)
        Γ(J.subscheme, J.subscheme.basicOpen t) (testAt ι d j a) = 0 := by
      change (ι.appLE (U j) (J.subscheme.basicOpen t)
        (J.subscheme.basicOpen_le t)).hom (ProjSpace.homogeneousRatioSection R n d a j) = 0
      rw [← Scheme.Hom.appLE_map' ι (J.subscheme.basicOpen_le t) hopen,
        CommRingCat.comp_apply]
      have hj' : U j ⊓ U i ≤ U j := inf_le_left
      have hi' : U j ⊓ U i ≤ U i := inf_le_right
      rw [show ι.appLE (U j) (ι ⁻¹ᵁ (U j ⊓ U i))
          (hopen ▸ J.subscheme.basicOpen_le t) =
          (Proj (𝒜[n])).presheaf.map (homOfLE hj').op ≫
            ι.app (U j ⊓ U i) by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE],
        CommRingCat.comp_apply]
      suffices hrestrict :
          ι.app (U j ⊓ U i) (rO hj' (ProjSpace.homogeneousRatioSection R n d a j)) = 0 by
        let transport := (J.subscheme.presheaf.map (eqToHom hopen).op).hom
        exact (congrArg transport hrestrict).trans (map_zero transport)
      rw [ProjSpace.homogeneousRatioSection_transition R n d a j i hj' hi', map_mul]
      have hres := ConcreteCategory.congr_hom
        (ι.naturality (homOfLE hi').op) (ProjSpace.homogeneousRatioSection R n d a i)
      simp only [CommRingCat.comp_apply] at hres
      have hzero : ι.app (U j ⊓ U i)
          (rO hi' (ProjSpace.homogeneousRatioSection R n d a i)) = 0 :=
        hres.trans ((congrArg _ hi).trans (map_zero _))
      rw [hzero, mul_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ _).mp hz
    exact ⟨k, hk⟩
  choose k hk using localPower
  refine ⟨Finset.univ.sup k, fun j => ?_⟩
  have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hk j, mul_zero]

private theorem presentationIdeal_localizes {n d : ℕ}
    (J : (Proj (𝒜[n])).IdealSheafData) (i : Fin (n + 1)) (f : 𝒜[n] d) :
    ProjSpace.homogeneousRatioSection R n d f i ∈ J.ideal
      ⟨ProjSpace.standardOpen R n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩ ↔
      ∃ k : ℕ, X i ^ k * f.val ∈ presentationIdeal J := by
  rw [← J.ker_subschemeι_app, RingHom.mem_ker]
  change testAt J.subschemeι d i f = 0 ↔ ∃ k : ℕ, X i ^ k * f.val ∈ presentationIdeal J
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := testAt_annihilate_on_charts J f i hf
    have hmul : X i ^ k * f.val ∈ 𝒜[n] (k + d) :=
      SetLike.mul_mem_graded (isHomogeneous_X_pow i k) f.property
    refine ⟨k, (mem_J_homogeneous J.subschemeι hmul).mpr fun j => ?_⟩
    exact (testAt_coordinate_pow_mul J f i j k hmul).trans (hk j)
  · rintro ⟨k, hk⟩
    have hmul : X i ^ k * f.val ∈ 𝒜[n] (k + d) :=
      SetLike.mul_mem_graded (isHomogeneous_X_pow i k) f.property
    have hz := (mem_J_homogeneous J.subschemeι hmul).mp hk i
    rwa [testAt_coordinate_pow_mul, ProjSpace.coordinateRatioSection_self, map_one,
      one_pow, one_mul] at hz

end ChartKernel

private theorem relativeProj_isPullback (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] :
    let R := Γ(S.left, ⊤)
    letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
    IsPullback (ProjSpace.map ℂ R n) (ProjSpace.π R n ≫ S.left.isoSpec.inv)
      (degreeProjectiveSpace n).hom S.hom := by
  dsimp only
  let R := Γ(S.left, ⊤)
  letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have h := (Proj.isPullback_projMap (Fin (n + 1)) ℂ R).flip
  change IsPullback (Proj.projMap (Fin (n + 1)) ℂ R)
    (Proj.projToSpec (Fin (n + 1)) R ≫ S.left.isoSpec.inv)
    (Proj.projToSpec (Fin (n + 1)) ℂ) S.hom
  exact h.of_iso (Iso.refl _) (Iso.refl _) S.left.isoSpec.symm (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage])


theorem projectiveFlattening_existsGradedPresentation_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ I, ProjectiveGradedPresents n I J := by
  let h := relativeProj_isPullback n (S := S)
  let e := h.isoPullback
  let K := J.comap e.hom
  exact ⟨presentationIdeal K, presentationIdeal_homogeneous K, e,
    h.isoPullback_hom_fst, h.isoPullback_hom_snd,
    fun i d f => presentationIdeal_localizes K (d := d) i f⟩

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedProofs
