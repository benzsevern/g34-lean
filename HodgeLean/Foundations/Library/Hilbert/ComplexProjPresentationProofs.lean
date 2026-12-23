module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentationDefs
import HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCechProofs
import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization

/-! # Proofs for the complex projective presentation and section rank -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open TopologicalSpace HomogeneousLocalization

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ComplexProjPresentationProofs

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt testAt_congr testAt_mul mem_J_homogeneous J_xMul_stable)

local notation "𝒜[" n "]" => homogeneousSubmodule (Fin (n + 1)) ℂ
local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

private theorem testAt_zero {n d : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (i : Fin (n + 1)) : testAt J.subschemeι d i (0 : 𝒜[n] d) = 0 := by
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection ℂ n d 0 i) = 0
  rw [ProjSpace.homogeneousRatioSection_zero, map_zero]

private theorem testAt_add {n d : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (i : Fin (n + 1)) (a b : 𝒜[n] d) :
    testAt J.subschemeι d i (a + b) =
      testAt J.subschemeι d i a + testAt J.subschemeι d i b := by
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection ℂ n d (a + b) i) = _
  rw [ProjSpace.homogeneousRatioSection_add, map_add]
  rfl

private def presentationIdeal {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) where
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
    (J : (degreeProjectiveSpace n).left.IdealSheafData) :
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
    ProjSpace.homogeneousRatioSection ℂ n k
      ⟨X i ^ k, isHomogeneous_X_pow i k⟩ j =
      ProjSpace.coordinateRatioSection ℂ n j i ^ k := by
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
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (a : 𝒜[n] d) (i j : Fin (n + 1)) (k : ℕ)
    (h : X i ^ k * a.val ∈ 𝒜[n] (k + d)) :
    testAt J.subschemeι (k + d) j ⟨X i ^ k * a.val, h⟩ =
      J.subschemeι.app _ (ProjSpace.coordinateRatioSection ℂ n j i) ^ k *
        testAt J.subschemeι d j a := by
  have hmul := testAt_mul J.subschemeι d k j a
    (⟨X i ^ k, isHomogeneous_X_pow i k⟩ : 𝒜[n] k) h
  have hratio := congrArg (J.subschemeι.app (ProjSpace.standardOpen ℂ n j))
    (ratio_coordinate_pow i j k)
  rw [map_pow] at hratio
  exact hmul.trans (congrArg (· * testAt J.subschemeι d j a) hratio)

private theorem presentationIdeal_saturated {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (a : MvPolynomial (Fin (n + 1)) ℂ)
    (ha : ∃ k : ℕ, ∀ b : 𝒜[n] k, b.val * a ∈ presentationIdeal J) :
    a ∈ presentationIdeal J := by
  classical
  obtain ⟨k, hk⟩ := ha
  rw [← DirectSum.sum_support_decompose 𝒜[n] a]
  apply Ideal.sum_mem
  intro d _
  apply (mem_J_homogeneous J.subschemeι (DirectSum.decompose 𝒜[n] a d).2).mpr
  intro i
  have hp : X i ^ k ∈ 𝒜[n] k := isHomogeneous_X_pow i k
  have hmem := presentationIdeal_homogeneous J (k + d) (hk ⟨X i ^ k, hp⟩)
  rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜[n] hp (Nat.le_add_right k d),
    Nat.add_sub_cancel_left] at hmem
  have hm : X i ^ k * (DirectSum.decompose 𝒜[n] a d).val ∈ 𝒜[n] (k + d) :=
    SetLike.mul_mem_graded hp (DirectSum.decompose 𝒜[n] a d).2
  have hprod := (mem_J_homogeneous J.subschemeι hm).mp hmem i
  rw [testAt_coordinate_pow_mul, ProjSpace.coordinateRatioSection_self, map_one,
    one_pow, one_mul] at hprod
  exact hprod

private theorem testAt_annihilate_on_charts {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (a : 𝒜[n] d) (i : Fin (n + 1)) (hi : testAt J.subschemeι d i a = 0) :
    ∃ k : ℕ, ∀ j : Fin (n + 1),
      J.subschemeι.app _ (ProjSpace.coordinateRatioSection ℂ n j i) ^ k *
        testAt J.subschemeι d j a = 0 := by
  classical
  let ι := J.subschemeι
  let U := ProjSpace.standardOpen ℂ n
  have localPower (j : Fin (n + 1)) :
      ∃ k : ℕ, ι.app (U j) (ProjSpace.coordinateRatioSection ℂ n j i) ^ k *
        testAt ι d j a = 0 := by
    let t := ι.app (U j) (ProjSpace.coordinateRatioSection ℂ n j i)
    have hopen : J.subscheme.basicOpen t = ι ⁻¹ᵁ (U j ⊓ U i) := by
      exact (Scheme.preimage_basicOpen ι (ProjSpace.coordinateRatioSection ℂ n j i)).symm.trans
        (congrArg (fun W => ι ⁻¹ᵁ W) (ProjSpace.coordinateRatioSection_basicOpen ℂ n j i))
    have hj : IsAffineOpen (U j) :=
      Proj.isAffineOpen_basicOpen 𝒜[n] _ (ProjSpace.X_mem_one ℂ n j) Nat.one_pos
    haveI := (hj.preimage ι).isLocalization_basicOpen t
    have hz : algebraMap Γ(J.subscheme, ι ⁻¹ᵁ U j)
        Γ(J.subscheme, J.subscheme.basicOpen t) (testAt ι d j a) = 0 := by
      change (ι.appLE (U j) (J.subscheme.basicOpen t)
        (J.subscheme.basicOpen_le t)).hom (ProjSpace.homogeneousRatioSection ℂ n d a j) = 0
      rw [← Scheme.Hom.appLE_map' ι (J.subscheme.basicOpen_le t) hopen,
        CommRingCat.comp_apply]
      have hj' : U j ⊓ U i ≤ U j := inf_le_left
      have hi' : U j ⊓ U i ≤ U i := inf_le_right
      rw [show ι.appLE (U j) (ι ⁻¹ᵁ (U j ⊓ U i))
          (hopen ▸ J.subscheme.basicOpen_le t) =
          (degreeProjectiveSpace n).left.presheaf.map (homOfLE hj').op ≫
            ι.app (U j ⊓ U i) by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE],
        CommRingCat.comp_apply]
      suffices hrestrict :
          ι.app (U j ⊓ U i) (rO hj' (ProjSpace.homogeneousRatioSection ℂ n d a j)) = 0 by
        let transport := (J.subscheme.presheaf.map (eqToHom hopen).op).hom
        exact (congrArg transport hrestrict).trans (map_zero transport)
      rw [ProjSpace.homogeneousRatioSection_transition ℂ n d a j i hj' hi', map_mul]
      have hres := ConcreteCategory.congr_hom
        (ι.naturality (homOfLE hi').op) (ProjSpace.homogeneousRatioSection ℂ n d a i)
      simp only [CommRingCat.comp_apply] at hres
      have hzero : ι.app (U j ⊓ U i)
          (rO hi' (ProjSpace.homogeneousRatioSection ℂ n d a i)) = 0 :=
        hres.trans ((congrArg _ hi).trans (map_zero _))
      rw [hzero, mul_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ _).mp hz
    exact ⟨k, hk⟩
  choose k hk using localPower
  refine ⟨Finset.univ.sup k, fun j => ?_⟩
  have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hk j, mul_zero]

theorem complexProj_exists_saturatedIdeal_aux
    {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    ∃ I : SaturatedIdeal n, ComplexProjPresents I J := by
  refine ⟨⟨presentationIdeal J, presentationIdeal_homogeneous J,
    presentationIdeal_saturated J⟩, fun i => ?_⟩
  let U : (degreeProjectiveSpace n).left.affineOpens :=
    ⟨ProjSpace.standardOpen ℂ n i,
      Proj.isAffineOpen_basicOpen 𝒜[n] _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos⟩
  apply le_antisymm
  · intro z hz
    let e := Proj.basicOpenIsoAway 𝒜[n] (X i) (ProjSpace.X_mem_one ℂ n i) Nat.one_pos
    obtain ⟨d, a, ha, hfrac⟩ := Away.mk_surjective 𝒜[n] (ProjSpace.X_mem_one ℂ n i) (e.inv z)
    have ha' : a ∈ 𝒜[n] d := by
      simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using ha
    have hzratio : ProjSpace.homogeneousRatioSection ℂ n d ⟨a, ha'⟩ i = z := by
      change e.hom (Away.mk 𝒜[n] (ProjSpace.X_mem_one ℂ n i) d a ha) = z
      rw [hfrac]
      exact ConcreteCategory.congr_hom e.inv_hom_id z
    have hz0 : testAt J.subschemeι d i ⟨a, ha'⟩ = 0 := by
      change J.subschemeι.app U.val (ProjSpace.homogeneousRatioSection ℂ n d ⟨a, ha'⟩ i) = 0
      rw [hzratio]
      change z ∈ RingHom.ker (J.subschemeι.app U.val).hom
      rwa [J.ker_subschemeι_app U]
    obtain ⟨k, hk⟩ := testAt_annihilate_on_charts J _ i hz0
    have hb : X i ^ k * a ∈ 𝒜[n] (k + d) :=
      SetLike.mul_mem_graded (isHomogeneous_X_pow i k) ha'
    apply Ideal.subset_span
    refine ⟨k + d, ⟨X i ^ k * a, hb⟩, ?_, ?_⟩
    · exact (mem_J_homogeneous J.subschemeι hb).mpr fun j =>
        (testAt_coordinate_pow_mul J ⟨a, ha'⟩ i j k hb).trans (hk j)
    · -- Multiplying by a power of the chart coordinate does not change its fraction.
      rw [← hzratio]
      unfold ProjSpace.homogeneousRatioSection
      apply congrArg (Proj.awayToSection 𝒜[n] (X i)).hom
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_mul, Submonoid.coe_one, SubmonoidClass.coe_pow,
        one_mul, mul_one, pow_add]
      ac_rfl
  · apply Ideal.span_le.mpr
    rintro z ⟨d, a, ha, rfl⟩
    change _ ∈ J.ideal U
    rw [← J.ker_subschemeι_app U, RingHom.mem_ker]
    exact (mem_J_homogeneous J.subschemeι a.2).mp ha i

theorem complexProj_eventual_sectionRank_aux
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) :
    ∃ b : ℕ, ∀ d ≥ b, quotientHilbertFunction n I.ideal d = complexProjQuotientRank J d := by
  obtain ⟨b, hb⟩ := QuotientHilbertCechProofs.quotientHilbertFunction_eventually_eq_cechH0_finrank_aux hIJ
  exact ⟨b, fun d hd => (hb d hd).trans (QuotientTwistComparison.finrank_pushforward J d)⟩

#print axioms complexProj_exists_saturatedIdeal_aux
#print axioms complexProj_eventual_sectionRank_aux

end ComplexProjPresentationProofs

end HodgeLean.Foundations.Library.Hilbert
