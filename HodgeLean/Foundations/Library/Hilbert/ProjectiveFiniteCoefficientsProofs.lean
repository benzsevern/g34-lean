module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Basic.Complex.Basic

import HodgeLean.Foundations.Library.BaseChange.ProjectivePresentationBaseChange
import HodgeLean.Foundations.Program.SchoenCycleC1AffineComapSections
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistingReconstruction
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Polynomial.Basic

/-! # Proofs for finite-coefficient projective models -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Cardinal

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveFiniteCoefficientsProofs

/-- A finite list of homogeneous equations lifts over a single finitely generated
intermediate field, preserving the degree of each equation. -/
theorem finiteHomogeneousForms_descend {σ : Type} {K : Type} [Field K] [CharZero K]
    {ι : Type} [Finite ι] (degree : ι → ℕ)
    (forms : ∀ i, homogeneousSubmodule σ K (degree i)) :
    ∃ k : IntermediateField ℚ K, k.FG ∧
      ∃ lifts : ∀ i, homogeneousSubmodule σ k (degree i),
        ∀ i, MvPolynomial.map (algebraMap k K) (lifts i).val = (forms i).val := by
  classical
  let coeffs : Set K := ⋃ i, (forms i).val.coeffs
  let k := IntermediateField.adjoin ℚ coeffs
  have hFinite : coeffs.Finite := Set.finite_iUnion fun i => (forms i).val.coeffs.finite_toSet
  have hLift (i : ι) : ∃ p : homogeneousSubmodule σ k (degree i),
      MvPolynomial.map (algebraMap k K) p.val = (forms i).val := by
    have hRange : (forms i).val ∈ Set.range (MvPolynomial.map (algebraMap k K)) := by
      apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      have hc' : c ∈ coeffs := Set.mem_iUnion.mpr ⟨i, hc⟩
      exact ⟨⟨c, IntermediateField.subset_adjoin ℚ coeffs hc'⟩, rfl⟩
    obtain ⟨p, hp⟩ := hRange
    have hHom : (MvPolynomial.map (algebraMap k K) p).IsHomogeneous (degree i) :=
      hp.symm ▸ (forms i).property
    exact ⟨⟨p, MvPolynomial.IsHomogeneous.of_map (algebraMap k K).injective hHom⟩, hp⟩
  choose lifts hlifts using hLift
  exact ⟨k, IntermediateField.fg_adjoin_of_finite hFinite, lifts, hlifts⟩

#print axioms finiteHomogeneousForms_descend

open Opposite CategoryTheory.Limits

private abbrev chart {R : Type} [Field R] (n : ℕ) (i : Fin (n + 1)) :
    (Proj (homogeneousSubmodule (Fin (n + 1)) R)).affineOpens :=
  ⟨ProjSpace.standardOpen R n i, Proj.isAffineOpen_basicOpen _ _
    (ProjSpace.X_mem_one R n i) Nat.one_pos⟩

private abbrev chartImmersion (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :=
  Proj.awayι (homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
    (ProjSpace.X_mem_one R n i) Nat.one_pos

private theorem chartImmersion_top (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :
    (chartImmersion R n i) ''ᵁ ⊤ = (chart (R := R) n i).1 :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (Proj.opensRange_awayι _ _ _ _)

private abbrev chartToTop (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :=
  (chartImmersion R n i).appLE (chart (R := R) n i).1 ⊤
    (by rw [← chartImmersion_top, Scheme.Hom.preimage_image_eq])

private noncomputable def chartSections (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :
    Γ(Proj (homogeneousSubmodule (Fin (n + 1)) R), (chart (R := R) n i).1) ≃+*
      MvPolynomial {j : Fin (n + 1) // j ≠ i} R := by
  let g := chartImmersion R n i
  let e := eqToIso (congrArg Opposite.op (chartImmersion_top R n i))
  have he : chartToTop R n i ≫ (g.appIso ⊤).inv =
      (Proj (homogeneousSubmodule (Fin (n + 1)) R)).presheaf.map e.inv := by
    rw [Scheme.Hom.appLE_appIso_inv] <;> rfl
  haveI : IsIso (chartToTop R n i ≫ (g.appIso ⊤).inv) := by
    rw [he]
    infer_instance
  letI : IsIso (chartToTop R n i) := IsIso.of_isIso_comp_right _ (g.appIso ⊤).inv
  exact (((asIso (chartToTop R n i)) ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).trans
    (ProjSpace.chartPolynomialEquiv R n i).toRingEquiv

private theorem appLE_eq_of_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem chartSections_map (R A : Type) [Field R] [Field A] [Algebra R A]
    (n : ℕ) (i : Fin (n + 1))
    (p : Γ(Proj (homogeneousSubmodule (Fin (n + 1)) R), (chart (R := R) n i).1)) :
    chartSections A n i ((ProjSpace.map R A n).appLE _ (chart (R := A) n i).1
      (ProjSpace.map_preimage_coordinate R A n i).ge p) =
        MvPolynomial.map (algebraMap R A) (chartSections R n i p) := by
  let f := ProjSpace.map R A n
  let g := Spec.map (CommRingCat.ofHom (ProjSpace.chartCoefficientMap R A n i))
  have hcomp : f.appLE (chart (R := R) n i).1 (chart (R := A) n i).1
      (ProjSpace.map_preimage_coordinate R A n i).ge ≫ chartToTop A n i =
      chartToTop R n i ≫ g.appTop := by
    have leftComp := Scheme.Hom.appLE_comp_appLE (chartImmersion A n i) f
      (chart (R := R) n i).1 (chart (R := A) n i).1 ⊤
      (ProjSpace.map_preimage_coordinate R A n i).ge
      (by rw [← chartImmersion_top, Scheme.Hom.preimage_image_eq])
    have rightComp := Scheme.Hom.appLE_comp_appLE g (chartImmersion R n i)
      (chart (R := R) n i).1 ⊤ ⊤
      (by rw [← chartImmersion_top, Scheme.Hom.preimage_image_eq]) le_rfl
    exact leftComp.trans ((appLE_eq_of_eq
      (ProjSpace.awayι_comp_coefficientMap R A n i) _ _ _ _).trans
        (rightComp.symm.trans
          (congrArg (chartToTop R n i ≫ ·) (g.appLE_eq_app (U := ⊤)))))
  have h := ConcreteCategory.congr_hom
    (show f.appLE (chart (R := R) n i).1 (chart (R := A) n i).1
        (ProjSpace.map_preimage_coordinate R A n i).ge ≫ chartToTop A n i ≫
          (Scheme.ΓSpecIso _).hom =
        chartToTop R n i ≫ (Scheme.ΓSpecIso _).hom ≫
          CommRingCat.ofHom (ProjSpace.chartCoefficientMap R A n i) from by
      rw [← Category.assoc, hcomp, Category.assoc, Scheme.ΓSpecIso_naturality]) p
  change ProjSpace.chartPolynomialEquiv A n i
      ((Scheme.ΓSpecIso _).hom (chartToTop A n i (f.appLE _ _
        (ProjSpace.map_preimage_coordinate R A n i).ge p))) = _
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  exact DFunLike.congr_fun (ProjSpace.chartCoefficientMap_polynomial R A n i) _

private theorem chart_cover (K : Type) [Field K] (n : ℕ) :
    ⨆ i : Fin (n + 1), (chart (R := K) n i).1 = ⊤ := by
  apply top_unique
  rw [← ProjSpace.iSup_twistingCover K n]
  exact iSup_le fun i => le_iSup (fun i => (chart (R := K) n i).1) i.down

private theorem ideal_map_chart {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom f]
    (J : X.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (h : f ⁻¹ᵁ U.1 = V.1) :
    (J.map f).ideal U = (J.ideal V).comap (f.appLE U.1 V.1 h.ge).hom := by
  obtain ⟨V, hV⟩ := V
  change f ⁻¹ᵁ U.1 = V at h
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  exact J.ideal_map_of_isAffineHom f U

theorem projectiveIdeal_exists_fg_model_aux (K : Type) [Field K] [CharZero K]
    (n : ℕ) (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) :
    ∃ k : IntermediateField ℚ K, k.FG ∧
      ∃ J₀ : (Proj (homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData,
        J₀.comap (ProjSpace.map k K n) = J := by
  classical
  have finiteGens (i : Fin (n + 1)) :
      ∃ s : Finset Γ(Proj (homogeneousSubmodule (Fin (n + 1)) K), (chart (R := K) n i).1),
        Ideal.span (s : Set _) = J.ideal (chart (R := K) n i) := by
    letI := isNoetherianRing_of_ringEquiv _ (chartSections K n i).symm
    exact (J.ideal (chart (R := K) n i)).fg_of_isNoetherianRing
  choose gens hgens using finiteGens
  let coeffs : Set K := ⋃ i, ⋃ p : gens i, (chartSections K n i p.val).coeffs
  have hfinite : coeffs.Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun p => (chartSections K n i p.val).coeffs.finite_toSet
  let k := IntermediateField.adjoin ℚ coeffs
  let f := ProjSpace.map k K n
  letI : IsAffineHom f := MorphismProperty.of_isPullback
    (ProjSpace.coefficientExtension_isPullback k K n).flip
    (show IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) from inferInstance)
  refine ⟨k, IntermediateField.fg_adjoin_of_finite hfinite, J.map f, ?_⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i => chart (R := K) n i) (chart_cover K n)
  intro i
  apply le_antisymm
  · exact Scheme.IdealSheafData.comap_map_le J f _
  · rw [← hgens i]
    apply Ideal.span_le.mpr
    intro p hp
    have hpre : f ⁻¹ᵁ (chart (R := k) n i).1 = (chart (R := K) n i).1 :=
      ProjSpace.map_preimage_coordinate k K n i
    let g := f.appLE (chart (R := k) n i).1 (chart (R := K) n i).1 hpre.ge
    have hpoly : chartSections K n i p ∈ Set.range (MvPolynomial.map (algebraMap k K)) := by
      apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      have hmem : c ∈ coeffs := Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hc⟩⟩
      exact ⟨⟨c, IntermediateField.subset_adjoin ℚ coeffs hmem⟩, rfl⟩
    obtain ⟨q, hq⟩ := hpoly
    let z := (chartSections k n i).symm q
    have hz : g z = p := (chartSections K n i).injective
      ((chartSections_map k K n i z).trans (by rw [RingEquiv.apply_symm_apply]; exact hq))
    have hJ : p ∈ J.ideal (chart (R := K) n i) :=
      hgens i ▸ Ideal.subset_span hp
    have hcontract : (J.map f).ideal (chart (R := k) n i) =
        (J.ideal (chart (R := K) n i)).comap g.hom :=
      ideal_map_chart f J _ _ hpre
    rw [HodgeLean.Foundations.Program.s2e_c1_affine_comap_appLE f (J.map f)
      (chart (R := k) n i) (chart (R := K) n i) hpre.ge]
    change p ∈ Ideal.map g.hom _
    rw [← hz]
    apply Ideal.mem_map_of_mem g.hom
    rw [hcontract, Ideal.mem_comap]
    change g z ∈ J.ideal (chart (R := K) n i)
    exact hz.symm ▸ hJ

theorem fgIntermediateField_embeds_complex_aux (K : Type) [Field K] [CharZero K]
    (k : IntermediateField ℚ K) (hk : k.FG) :
    Nonempty (k →+* ℂ) := by
  letI : Algebra.EssFiniteType ℚ k := IntermediateField.essFiniteType_iff.mpr hk
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ k
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hComplex : ℵ₀ < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor ℵ₀
  have hCard := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    ((↑) : t → ℂ) ht (Cardinal.mk_le_aleph0 (α := ℚ)) hComplex
  obtain ⟨ι⟩ := (Cardinal.le_def s t).mp
    (le_of_lt ((Cardinal.lt_aleph0_of_finite s).trans (hCard ▸ hComplex)))
  have hIndependent := ht.1.comp ι ι.injective
  let eval : MvPolynomial s ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval fun i => (ι i : ℂ)
  have hEval : Function.Injective eval :=
    algebraicIndependent_iff_injective_aeval.mp hIndependent
  let S := Algebra.adjoin ℚ (Set.range ((↑) : s → k))
  let coordinates := hs.1.aevalEquiv.symm
  let f : S →+* ℂ := eval.toRingHom.comp coordinates.toRingEquiv.toRingHom
  have hf : Function.Injective f := hEval.comp coordinates.injective
  letI : Algebra S ℂ := f.toAlgebra
  letI : Module.IsTorsionFree S ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  letI : Algebra.IsAlgebraic S k := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : k →ₐ[S] ℂ).toRingHom⟩

open Scheme.Modules

theorem projectiveTwist_coefficientExtension_commRing_aux (R A : Type) [CommRing R] [CommRing A]
    [Algebra R A] (n d : ℕ) :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map R A n)).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d) ≅ (ProjSpace.twistingSheaf A n).tensorPow d) := by
  let square := ProjSpace.coefficientExtension_isPullback R A n
  obtain ⟨P, _, hmap, _⟩ := ProjPresentation.exists_baseChange_of_isPullback square
    (ProjSpace.twistingSheafPresentation R n)
  have hP : P.toProj = 𝟙 _ := by
    apply square.hom_ext
    · exact hmap.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact P.toProj_π.trans (Category.id_comp _).symm
  obtain ⟨e⟩ := twistingSheaf_iso_of_identityPresentation A n _ P hP
  exact ⟨pullbackTensorPowIso (ProjSpace.map R A n) (ProjSpace.twistingSheaf R n) d ≪≫
    tensorPowMapIso e d⟩

#print axioms projectiveTwist_coefficientExtension_commRing_aux

theorem projectiveTwist_coefficientExtension_aux (R A : Type) [Field R] [Field A] [Algebra R A]
    (n d : ℕ) :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map R A n)).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d) ≅ (ProjSpace.twistingSheaf A n).tensorPow d) :=
  projectiveTwist_coefficientExtension_commRing_aux R A n d

end ProjectiveFiniteCoefficientsProofs
end HodgeLean.Foundations.Library.Hilbert
