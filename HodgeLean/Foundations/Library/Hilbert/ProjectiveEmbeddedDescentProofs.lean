module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
import Mathlib.RingTheory.FinitePresentation
import HodgeLean.Foundations.Library.Hilbert.ProjectiveChartIdealComapProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatRefinement
import HodgeLean.Foundations.Program.SchoenTowerL1bAffineIdeal
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveEmbeddedDescentProofs

/-- For a closed subscheme and its ambient scheme locally of finite
presentation over an affine base, the defining ideal on each affine chart
is finitely generated.
Source: Stacks Project (2026), Lemma 10.6.2(4) (Tag 00F4) and
Lemma 29.22.7 (Tag 01TV), affine argument, checked against source. -/
theorem affineChart_ideal_fg_of_projection_finitePresentation
    {X S : Scheme} [IsAffine S] (q : X ⟶ S)
    (J : X.IdealSheafData) [LocallyOfFinitePresentation q]
    [LocallyOfFinitePresentation (J.subschemeι ≫ q)] (U : X.affineOpens) :
    (J.ideal U).FG := by
  let j := J.subschemeι
  let V := j ⁻¹ᵁ U.1
  have hV : IsAffineOpen V := U.2.preimage j
  let a := q.appLE ⊤ U.1 (by rw [Scheme.Hom.preimage_top]; exact le_top)
  let b := j.app U.1
  have hab : (a ≫ b).hom.FinitePresentation := by
    dsimp only [a, b]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE
      (j ≫ q) (isAffineOpen_top S) hV _
  have ha : a.hom.FinitePresentation :=
    LocallyOfFinitePresentation.finitePresentation_appLE q (isAffineOpen_top S) U.2 _
  letI : Algebra Γ(S, ⊤) Γ(X, U.1) := a.hom.toAlgebra
  letI : Algebra Γ(S, ⊤) Γ(J.subscheme, V) := (a ≫ b).hom.toAlgebra
  letI : Algebra.FinitePresentation Γ(S, ⊤) Γ(X, U.1) :=
    RingHom.finitePresentation_algebraMap.mp ha
  letI : Algebra.FinitePresentation Γ(S, ⊤) Γ(J.subscheme, V) :=
    RingHom.finitePresentation_algebraMap.mp hab
  let φ : Γ(X, U.1) →ₐ[Γ(S, ⊤)] Γ(J.subscheme, V) :=
    { b.hom with commutes' := fun _ => rfl }
  rw [← J.ker_subschemeι_app U]
  exact Algebra.FinitePresentation.ker_fG_of_surjective φ (J.subschemeι_app_surjective U)

#print axioms affineChart_ideal_fg_of_projection_finitePresentation

private theorem exists_finiteType_affine_coefficient_stage (T : Over (Spec ↧ℂ))
    (coeffs : Set Γ(T.left, ⊤)) (hfinite : coeffs.Finite) :
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (g : T ⟶ S), LocallyOfFiniteType S.hom ∧ coeffs ⊆ Set.range g.left.appTop.hom := by
  let A := Γ(T.left, ⊤)
  let φ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ T.hom.appTop).hom
  letI : Algebra ℂ A := φ.toAlgebra
  let A₀ := Algebra.adjoin ℂ coeffs
  letI : Algebra.FiniteType ℂ A₀ := A₀.fg_iff_finiteType.mp
    ⟨hfinite.toFinset, by rw [hfinite.coe_toFinset]⟩
  letI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℂ A₀
  let i := CommRingCat.ofHom A₀.val.toRingHom
  let s := CommRingCat.ofHom (algebraMap ℂ A₀)
  let S : Over (Spec ↧ℂ) := Over.mk (Spec.map s)
  have hc : s ≫ i = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ T.hom.appTop :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  let g : T ⟶ S := Over.homMk (T.left.toSpecΓ ≫ Spec.map i) (by
    change (T.left.toSpecΓ ≫ Spec.map i) ≫ Spec.map s = T.hom
    rw [Category.assoc, ← Spec.map_comp, hc, Spec.map_comp,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])
  have hw : (Scheme.ΓSpecIso (CommRingCat.of A₀)).inv ≫ g.left.appTop = i := by
    change (Scheme.ΓSpecIso (CommRingCat.of A₀)).inv ≫
      (T.left.toSpecΓ ≫ Spec.map i).appTop = i
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  refine ⟨S, inferInstanceAs (IsAffine (Spec (CommRingCat.of A₀))),
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of A₀))), g, ?_, ?_⟩
  · change LocallyOfFiniteType (Spec.map s)
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ A₀)
  · intro c hc
    let a : A₀ := ⟨c, Algebra.subset_adjoin hc⟩
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of A₀)).inv a,
      ConcreteCategory.congr_hom hw a⟩

private theorem ideal_map_chart {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom f]
    (J : X.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (h : f ⁻¹ᵁ U.1 = V.1) :
    (J.map f).ideal U = (J.ideal V).comap (f.appLE U.1 V.1 h.ge).hom := by
  obtain ⟨V, hV⟩ := V
  change f ⁻¹ᵁ U.1 = V at h
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  exact J.ideal_map_of_isAffineHom f U

set_option maxHeartbeats 400000 in
theorem projectiveFlattening_exists_finiteType_embeddedModel_aux (n : ℕ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom
    LocallyOfFinitePresentation p → QuasiCompact p → QuasiSeparated p →
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (g : T ⟶ S) (I : (Product (degreeProjectiveSpace n) S).IdealSheafData),
      LocallyOfFiniteType S.hom ∧
        LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd
          (degreeProjectiveSpace n).hom S.hom) ∧
        I.comap (productMap (degreeProjectiveSpace n) g) = J := by
  classical
  let X := degreeProjectiveSpace n
  let qT := pullback.snd X.hom T.hom
  dsimp only
  intro hfp _ _
  letI := hfp
  letI : IsProjective X.hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProper X.hom := IsProjective.isProper
  letI : LocallyOfFinitePresentation X.hom := inferInstance
  letI : LocallyOfFinitePresentation qT :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom T.hom))
  let aT : IsAffine T.left := inferInstance
  obtain ⟨U, e, cover, preimage, compat⟩ :=
    ProjectiveChartIdealComapProofs.exists_projectiveProduct_chart_ideal_comap_preimage n
  have hgen (i : Fin (n + 1)) :
      ∃ s : Finset Γ(Product X T, (U T aT i).1), Ideal.span (s : Set _) = J.ideal (U T aT i) :=
    affineChart_ideal_fg_of_projection_finitePresentation qT J (U T aT i)
  choose gens hgens using hgen
  let coeffs : Set Γ(T.left, ⊤) := ⋃ i, ⋃ p : gens i, (e T aT i p.val).coeffs
  have hfinite : coeffs.Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun p => (e T aT i p.val).coeffs.finite_toSet
  obtain ⟨S, aS, nS, g, hS, hrange⟩ :=
    exists_finiteType_affine_coefficient_stage T coeffs hfinite
  letI := aS
  letI := nS
  let f := productMap X g
  let qS := pullback.snd X.hom S.hom
  letI : IsAffineHom f := MorphismProperty.of_isPullback
    (HodgeLean.Foundations.Curves.Picard.Families.productMap_isPullback X g).flip
    (show IsAffineHom g.left from inferInstance)
  let I := J.map f
  refine ⟨S, aS, nS, g, I, hS, ?_, ?_⟩
  · exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
      (inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ qS)))
  · have hcover : ⨆ i : Fin (n + 1), (U T aT i).1 = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨i, hxi⟩ := cover T aT x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hxi⟩
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i => U T aT i) hcover
    intro i
    apply le_antisymm
    · exact Scheme.IdealSheafData.comap_map_le J f _
    · rw [← hgens i]
      apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨h, he, _⟩ := compat aS aT g i
      have hpoly : e T aT i p ∈ Set.range (MvPolynomial.map g.left.appTop.hom) := by
        apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
        intro c hc
        exact hrange (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hc⟩⟩)
      obtain ⟨r, hr⟩ := hpoly
      let z := (e S aS i).symm r
      let b := f.appLE (U S aS i).1 (U T aT i).1 h
      have hbz : b z = p := by
        apply (e T aT i).injective
        have hh := DFunLike.congr_fun he z
        change e T aT i (b z) = MvPolynomial.map g.left.appTop.hom (e S aS i z) at hh
        exact hh.trans ((congrArg (MvPolynomial.map g.left.appTop.hom)
          ((e S aS i).apply_symm_apply r)).trans hr)
      have hpJ : p ∈ J.ideal (U T aT i) :=
        (hgens i) ▸ Ideal.subset_span hp
      have hzI : z ∈ I.ideal (U S aS i) := by
        have hh := preimage aS aT g i
        change z ∈ (J.map f).ideal (U S aS i)
        rw [ideal_map_chart f J (U S aS i) (U T aT i) hh]
        change b z ∈ J.ideal (U T aT i)
        rw [hbz]
        exact hpJ
      rw [HodgeLean.Foundations.Program.s2v_l1b_comap_ideal_affine_charts
        f I (U S aS i) (U T aT i) h, ← hbz]
      exact Ideal.mem_map_of_mem b.hom hzI

#print axioms projectiveFlattening_exists_finiteType_embeddedModel_aux

theorem projectiveFlattening_exists_flat_refinement_aux (n : ℕ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] (g : T ⟶ S)
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hfp : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd
      (degreeProjectiveSpace n).hom S.hom))
    (hflat : Flat ((I.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f : T ⟶ S') (h : S' ⟶ S),
      f ≫ h = g ∧ LocallyOfFiniteType h.left ∧
        Flat ((I.comap (productMap (degreeProjectiveSpace n) h)).subschemeι ≫
          pullback.snd (degreeProjectiveSpace n).hom S'.hom) := by
  exact embeddedFlat_exists_finiteType_refinement (degreeProjectiveSpace n)
    (by
      letI : IsProjective (degreeProjectiveSpace n).hom :=
        HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
      letI : IsProper (degreeProjectiveSpace n).hom := IsProjective.isProper
      infer_instance)
    g I hfp hflat

#print axioms projectiveFlattening_exists_flat_refinement_aux

end ProjectiveEmbeddedDescentProofs

end HodgeLean.Foundations.Library.Hilbert
