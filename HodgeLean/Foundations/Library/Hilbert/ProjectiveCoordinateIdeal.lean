module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization Opposite
open TopologicalSpace
open Scheme.Modules.GlueOfCocycle

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt testAt_congr testAt_mul mem_J_homogeneous J_xMul_stable)

variable {R : Type} [CommRing R]
variable {Z : Scheme.{0}}

set_option hygiene false in
local notation "𝒜[" n "]" => homogeneousSubmodule (Fin (n + 1)) R
local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

private theorem testAt_zero {n d : ℕ} (ι : Z ⟶ Proj (𝒜[n]))
    (i : Fin (n + 1)) : testAt ι d i (0 : 𝒜[n] d) = 0 := by
  change ι.app _ (ProjSpace.homogeneousRatioSection R n d 0 i) = 0
  rw [ProjSpace.homogeneousRatioSection_zero, map_zero]

private theorem testAt_add {n d : ℕ} (ι : Z ⟶ Proj (𝒜[n]))
    (i : Fin (n + 1)) (a b : 𝒜[n] d) :
    testAt ι d i (a + b) =
      testAt ι d i a + testAt ι d i b := by
  change ι.app _ (ProjSpace.homogeneousRatioSection R n d (a + b) i) = _
  rw [ProjSpace.homogeneousRatioSection_add, map_add]
  rfl

/-- The ideal of homogeneous equations of a closed immersion, constructed from its standard chart
kernels. Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Exercise II.5.10, citation not
checked against the text. -/
def presentationIdeal {n : ℕ} (ι : Z ⟶ Proj (𝒜[n])) :
    Ideal (MvPolynomial (Fin (n + 1)) R) where
  carrier := {a | a ∈ chartKernel ι}
  zero_mem' := (chartKernel ι).zero_mem
  add_mem' := (chartKernel ι).add_mem
  smul_mem' := by
    intro f a ha
    change f * a ∈ chartKernel ι
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (chartKernel ι).smul_mem c ha
    | add p q hp hq =>
      rw [add_mul]
      exact (chartKernel ι).add_mem hp hq
    | mul_X p i hp =>
      have h := J_xMul_stable ι i (p * a) hp
      change X i * (p * a) ∈ chartKernel ι at h
      have heq : (p * X i) * a = X i * (p * a) := by ac_rfl
      rw [heq]
      exact h

/-- The chart kernel is homogeneous. Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Exercise
II.5.10, citation not checked against the text. -/
theorem presentationIdeal_homogeneous {n : ℕ}
    (ι : Z ⟶ Proj (𝒜[n])) :
    (presentationIdeal ι).IsHomogeneous 𝒜[n] := by
  intro d a ha
  apply (mem_J_homogeneous ι (DirectSum.decompose 𝒜[n] a d).2).mpr
  change a ∈ chartKernel ι at ha
  refine Submodule.iSup_induction
    (motive := fun q => ∀ i, testAt ι d i (DirectSum.decompose 𝒜[n] q d) = 0)
    _ ha (fun e q hq i => ?_) (fun i => ?_) (fun a b ha hb i => ?_)
  · obtain ⟨⟨q, hq⟩, htest, rfl⟩ := hq
    rcases eq_or_ne e d with rfl | hed
    · exact (testAt_congr ι rfl i (DirectSum.decompose 𝒜[n] q e).2 hq
        (DirectSum.decompose_of_mem_same 𝒜[n] hq)).trans (htest i)
    · exact (testAt_congr ι rfl i (DirectSum.decompose 𝒜[n] q d).2
        (Submodule.zero_mem _) (DirectSum.decompose_of_mem_ne 𝒜[n] hq hed)).trans
        (testAt_zero ι i)
  · rw [DirectSum.decompose_zero, DFinsupp.zero_apply]
    exact testAt_zero ι i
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
    (ι : Z ⟶ Proj (𝒜[n]))
    (a : 𝒜[n] d) (i j : Fin (n + 1)) (k : ℕ)
    (h : X i ^ k * a.val ∈ 𝒜[n] (k + d)) :
    testAt ι (k + d) j ⟨X i ^ k * a.val, h⟩ =
      ι.app _ (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt ι d j a := by
  have hmul := testAt_mul ι d k j a
    (⟨X i ^ k, isHomogeneous_X_pow i k⟩ : 𝒜[n] k) h
  have hratio := congrArg (ι.app (ProjSpace.standardOpen R n j))
    (ratio_coordinate_pow i j k)
  rw [map_pow] at hratio
  exact hmul.trans (congrArg (· * testAt ι d j a) hratio)

/-- The coordinate ideal is saturated with respect to the irrelevant ideal. Source: Hartshorne,
Algebraic Geometry (GTM 52, 1977), Exercise II.5.10, citation not checked against the text. -/
theorem presentationIdeal_saturated {n : ℕ} (ι : Z ⟶ Proj (𝒜[n]))
    (a : MvPolynomial (Fin (n + 1)) R)
    (ha : ∃ k : ℕ, ∀ b : 𝒜[n] k, b.val * a ∈ presentationIdeal ι) :
    a ∈ presentationIdeal ι := by
  classical
  obtain ⟨k, hk⟩ := ha
  rw [← DirectSum.sum_support_decompose 𝒜[n] a]
  apply Ideal.sum_mem
  intro d _
  apply (mem_J_homogeneous ι (DirectSum.decompose 𝒜[n] a d).2).mpr
  intro i
  have hp : X i ^ k ∈ 𝒜[n] k := isHomogeneous_X_pow i k
  have hmem := presentationIdeal_homogeneous ι (k + d) (hk ⟨X i ^ k, hp⟩)
  rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜[n] hp (Nat.le_add_right k d),
    Nat.add_sub_cancel_left] at hmem
  have hm : X i ^ k * (DirectSum.decompose 𝒜[n] a d).val ∈ 𝒜[n] (k + d) :=
    SetLike.mul_mem_graded hp (DirectSum.decompose 𝒜[n] a d).2
  have hprod := (mem_J_homogeneous ι hm).mp hmem i
  rw [testAt_coordinate_pow_mul, ProjSpace.coordinateRatioSection_self, map_one,
    one_pow, one_mul] at hprod
  exact hprod

private theorem testAt_annihilate_on_charts {n d : ℕ}
    (ι : Z ⟶ Proj (𝒜[n]))
    [IsClosedImmersion ι] (a : 𝒜[n] d) (i : Fin (n + 1)) (hi : testAt ι d i a = 0) :
    ∃ k : ℕ, ∀ j : Fin (n + 1),
      ι.app _ (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt ι d j a = 0 := by
  classical
  let U := ProjSpace.standardOpen R n
  have localPower (j : Fin (n + 1)) :
      ∃ k : ℕ, ι.app (U j) (ProjSpace.coordinateRatioSection R n j i) ^ k *
        testAt ι d j a = 0 := by
    let t := ι.app (U j) (ProjSpace.coordinateRatioSection R n j i)
    have hopen : Z.basicOpen t = ι ⁻¹ᵁ (U j ⊓ U i) := by
      exact (Scheme.preimage_basicOpen ι (ProjSpace.coordinateRatioSection R n j i)).symm.trans
        (congrArg (fun W => ι ⁻¹ᵁ W) (ProjSpace.coordinateRatioSection_basicOpen R n j i))
    have hj : IsAffineOpen (U j) :=
      Proj.isAffineOpen_basicOpen 𝒜[n] _ (ProjSpace.X_mem_one R n j) Nat.one_pos
    haveI := (hj.preimage ι).isLocalization_basicOpen t
    have hz : algebraMap Γ(Z, ι ⁻¹ᵁ U j)
        Γ(Z, Z.basicOpen t) (testAt ι d j a) = 0 := by
      change (ι.appLE (U j) (Z.basicOpen t)
        (Z.basicOpen_le t)).hom (ProjSpace.homogeneousRatioSection R n d a j) = 0
      rw [← Scheme.Hom.appLE_map' ι (Z.basicOpen_le t) hopen,
        CommRingCat.comp_apply]
      have hj' : U j ⊓ U i ≤ U j := inf_le_left
      have hi' : U j ⊓ U i ≤ U i := inf_le_right
      rw [show ι.appLE (U j) (ι ⁻¹ᵁ (U j ⊓ U i))
          (hopen ▸ Z.basicOpen_le t) =
          (Proj (𝒜[n])).presheaf.map (homOfLE hj').op ≫
            ι.app (U j ⊓ U i) by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE],
        CommRingCat.comp_apply]
      suffices hrestrict :
          ι.app (U j ⊓ U i) (rO hj' (ProjSpace.homogeneousRatioSection R n d a j)) = 0 by
        let transport := (Z.presheaf.map (eqToHom hopen).op).hom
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

/-- Localization of the homogeneous equations gives the ideal of the subscheme on each standard
chart. Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Proposition II.5.9, citation not
checked against the text. -/
theorem presentationIdeal_localizes {n d : ℕ}
    (ι : Z ⟶ Proj (𝒜[n])) [IsClosedImmersion ι] (i : Fin (n + 1)) (f : 𝒜[n] d) :
    ProjSpace.homogeneousRatioSection R n d f i ∈ ι.ker.ideal
      ⟨ProjSpace.standardOpen R n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩ ↔
      ∃ k : ℕ, X i ^ k * f.val ∈ presentationIdeal ι := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change testAt ι d i f = 0 ↔ ∃ k : ℕ, X i ^ k * f.val ∈ presentationIdeal ι
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := testAt_annihilate_on_charts ι f i hf
    have hmul : X i ^ k * f.val ∈ 𝒜[n] (k + d) :=
      SetLike.mul_mem_graded (isHomogeneous_X_pow i k) f.property
    refine ⟨k, (mem_J_homogeneous ι hmul).mpr fun j => ?_⟩
    exact (testAt_coordinate_pow_mul ι f i j k hmul).trans (hk j)
  · rintro ⟨k, hk⟩
    have hmul : X i ^ k * f.val ∈ 𝒜[n] (k + d) :=
      SetLike.mul_mem_graded (isHomogeneous_X_pow i k) f.property
    have hz := (mem_J_homogeneous ι hmul).mp hk i
    rwa [testAt_coordinate_pow_mul, ProjSpace.coordinateRatioSection_self, map_one,
      one_pow, one_mul] at hz

private theorem notMem_basicOpen_ratio {n d : ℕ} (i : Fin (n + 1))
    (x : ProjectiveSpectrum (𝒜[n])) (hi : X i ∉ x.asHomogeneousIdeal)
    (f : 𝒜[n] d) :
    x ∉ (Proj (𝒜[n])).basicOpen (ProjSpace.homogeneousRatioSection R n d f i) ↔
      f.val ∈ x.asHomogeneousIdeal := by
  let U := ProjSpace.standardOpen R n i
  let a : NumDenSameDeg (𝒜[n]) (Submonoid.powers (X i)) :=
    ⟨d • 1, ⟨f.val, by simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using f.property⟩,
      ⟨X i ^ d, SetLike.pow_mem_graded d (ProjSpace.X_mem_one R n i)⟩, ⟨d, rfl⟩⟩
  let x' : Proj (𝒜[n]) := x
  have hx' : x' ∈ U := hi
  let e := (Proj.stalkIso' (𝒜[n]) x).toCommRingCatIso
  have hpow : Submonoid.powers (X i) ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hi)
  let g := HomogeneousLocalization.mapId (𝒜[n]) hpow
  letI : IsLocalHom e.inv.hom := isLocalHom_of_isIso e.inv
  have hg : (Proj (𝒜[n])).presheaf.germ U x' hx'
      (ProjSpace.homogeneousRatioSection R n d f i) = e.inv (g (.mk a)) :=
    ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ (𝒜[n]) (X i) x hi)
      (HomogeneousLocalization.mk a)
  have hx := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (𝒜[n]) ⟨x, hi⟩ a
  have hq := ProjectiveSpectrum.Proj.toSpec_base_apply_eq_comap (𝒜[n])
    (f := X i) ⟨x, hi⟩
  have hmem := congrArg (fun q : PrimeSpectrum (Away (𝒜[n]) (X i)) ↦
    HomogeneousLocalization.mk a ∈ q.asIdeal) hq
  refine (not_congr (Scheme.mem_basicOpen _ _ x' hx')).trans ?_
  exact (not_congr ((congrArg IsUnit hg).to_iff.trans (isUnit_map_iff e.inv.hom _))).trans
    (hmem.symm.to_iff.trans hx)

/-- The underlying closed subset is the projective vanishing locus of its homogeneous coordinate
ideal. Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Proposition II.5.9, citation not
checked against the text. -/
theorem range_eq_zeroLocus {n : ℕ} (ι : Z ⟶ Proj (𝒜[n])) [IsClosedImmersion ι] :
    Set.range ι = ProjectiveSpectrum.zeroLocus (𝒜[n]) (presentationIdeal ι : Set _) := by
  ext x
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), X i ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    exact x.not_irrelevant_le ((ProjSpace.irrelevant_le_span_X R n).trans
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
  let U : (Proj (𝒜[n])).affineOpens := ⟨ProjSpace.standardOpen R n i,
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) one_pos⟩
  have hs : (ι.ker.support : Set _) = Set.range ι := by
    rw [Scheme.Hom.support_ker, ι.isClosedEmbedding.isClosed_range.closure_eq]
  have hxSupport : x ∈ Set.range ι ↔ x ∈ ι.ker.support :=
    (show x ∈ Set.range ι ↔ x ∈ (ι.ker.support : Set (Proj (𝒜[n]))) by rw [hs])
  change x ∈ Set.range ι ↔ presentationIdeal ι ≤ x.asHomogeneousIdeal.toIdeal
  rw [hxSupport, Scheme.IdealSheafData.mem_support_iff_of_mem (I := ι.ker) (U := U)
    (show x ∈ U.1 from hi), Scheme.mem_zeroLocus_iff]
  change (∀ f ∈ ι.ker.ideal U, x ∉ (Proj (𝒜[n])).basicOpen f) ↔
    presentationIdeal ι ≤ x.asHomogeneousIdeal.toIdeal
  constructor
  · intro hx f hf
    rw [← sum_homogeneousComponent f]
    apply Ideal.sum_mem
    intro d _
    let g : 𝒜[n] d := ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩
    have hg : g.val ∈ presentationIdeal ι :=
      homogeneousComponent_mem_of_mem (presentationIdeal_homogeneous ι) hf d
    exact (notMem_basicOpen_ratio i x hi g).mp (hx _
      ((presentationIdeal_localizes ι i g).mpr ⟨0, by simpa only [pow_zero, one_mul] using hg⟩))
  · intro hx s hs'
    let e := Proj.basicOpenIsoAway (𝒜[n]) (X i) (ProjSpace.X_mem_one R n i) one_pos
    obtain ⟨d, f, hf, he⟩ := Away.mk_surjective (𝒜[n]) (ProjSpace.X_mem_one R n i) (e.inv s)
    let g : 𝒜[n] d := ⟨f, by simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using hf⟩
    have hg : ProjSpace.homogeneousRatioSection R n d g i = s := by
      change e.hom (Away.mk (𝒜[n]) (ProjSpace.X_mem_one R n i) d f hf) = s
      rw [he]
      exact ConcreteCategory.congr_hom e.inv_hom_id s
    rw [← hg] at hs' ⊢
    obtain ⟨k, hk⟩ := (presentationIdeal_localizes ι i g).mp hs'
    exact (notMem_basicOpen_ratio i x hi g).mpr
      ((x.isPrime.mem_or_mem (hx hk)).resolve_left
        (fun h ↦ hi (x.isPrime.mem_of_pow_mem k h)))

#print axioms presentationIdeal
#print axioms presentationIdeal_homogeneous
#print axioms presentationIdeal_saturated
#print axioms presentationIdeal_localizes
#print axioms range_eq_zeroLocus

end HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal
