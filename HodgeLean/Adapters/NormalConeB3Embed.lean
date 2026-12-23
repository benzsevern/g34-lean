module

public import HodgeLean.Adapters.NormalConeB3Defs
public import HodgeLean.Adapters.NormalConeB3Regular
public import HodgeLean.Adapters.NormalConeB2Unique

@[expose] public section

/-! # Diagonal cone coefficient: the cone embedding

The zero fibre of a deformation family maps into the normal bundle by a closed immersion, glued
from the affine pieces `Spec gr_{I(U)} Γ(X, U) ⟶ Spec Sym(I(U)/I(U)²)`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData}

/-- Restriction carries the ideal of an ideal sheaf into the ideal, for any inclusion of affine
opens.
Source: Mathlib, `Scheme.IdealSheafData.ideal_le_comap_ideal`. -/
theorem a3b3_res_ideal_le (I : X.IdealSheafData) {W U : X.affineOpens} (h : W ≤ U) :
    (I.ideal U).map (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom ≤ I.ideal W :=
  Ideal.map_le_iff_le_comap.2 (I.ideal_le_comap_ideal h)

/-- The charts of a deformation family are compatible with restriction to a smaller affine open:
the inclusion of the preimages followed by the larger chart is the smaller chart followed by the
functorial map of the extended Rees algebras.
Source: Fulton, *Intersection Theory*, second edition, §5.1, p. 88; theorem `a3b2_hom_ext`. -/
theorem a3b3_chart_restrict (D : A3b2Deformation k X p I) {W U : X.affineOpens} (h : W ≤ U) :
    D.M.homOfLE (D.toX.preimage_mono (show W.1 ≤ U.1 from h)) ≫ (D.chart U).hom =
      (D.chart W).hom ≫ Spec.map (CommRingCat.ofHom (a3b2_deformationMap
        (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h))) := by
  have := a3b2_flat_toLine D
  rw [← cancel_mono ((D.chart U).inv ≫ (D.toX ⁻¹ᵁ U.1).ι)]
  rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
  refine a3b2_hom_ext D _ _ ?_ ?_
  · symm
    simp only [Category.assoc]
    rw [a3b2_ι_toX, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    have : (a3b2_deformationMap (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom (I.ideal U) (I.ideal W)
        (a3b3_res_ideal_le I h)).comp (algebraMap Γ(X, U.1) _) =
        (algebraMap Γ(X, W.1) _).comp (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom :=
      RingHom.ext fun r => a3b2_deformationMap_algebraMap _ _ _ (a3b3_res_ideal_le I h) r
    rw [this, CommRingCat.ofHom_comp, Spec.map_comp_assoc, CommRingCat.ofHom_hom,
      IsAffineOpen.map_fromSpec (show IsAffineOpen U.1 from U.2) (show IsAffineOpen W.1 from W.2),
      a3b2_ι_toX]
  · symm
    simp only [Category.assoc]
    rw [a3b2_ι_toLine, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      a3b2_lineMap_res, a3b2_fieldMap_res, a3b2_ι_toLine]


section gluing
open Scheme.AffineZariskiSite

variable {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-- The charts of a relative gluing are compatible with the restriction maps of the diagram.
Source: Mathlib, `CategoryTheory.Limits.colimit.w`. -/
theorem a3b3_glueChart_restrict {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    (relativeGluingData H).cover.f U = Spec.map (F.map f.op) ≫ (relativeGluingData H).cover.f V :=
  have : ((relativeGluingData H).functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  (colimit.w (relativeGluingData H).functor f).symm

/-- A chart of a relative gluing lies over the affine open through the structure map.
Source: Mathlib, `Scheme.Cover.RelativeGluingData.ι_toBase` and `IsAffineOpen.isoSpec_inv_ι`. -/
theorem a3b3_glueChart_toBase (U : X.AffineZariskiSite) :
    (relativeGluingData H).cover.f U ≫ (relativeGluingData H).toBase =
      Spec.map (α.app (Opposite.op U)) ≫ U.2.fromSpec := by
  have : ((relativeGluingData H).functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  change colimit.ι (relativeGluingData H).functor U ≫ (relativeGluingData H).toBase = _
  rw [Scheme.Cover.RelativeGluingData.ι_toBase]
  change (Spec.map (α.app (Opposite.op U)) ≫ U.2.isoSpec.inv) ≫ U.1.ι = _
  exact (Category.assoc _ _ _).trans (congrArg _ (IsAffineOpen.isoSpec_inv_ι U.2))

end gluing

/-- The spectrum of a ring map on global sections.
Source: Mathlib, `AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality`. -/
theorem a3b3_appTop_SpecMap {R S : CommRingCat.{u}} {T : Scheme.{u}} (A : T ⟶ Spec S) (φ : R ⟶ S)
    (x : R) : (A ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv x) =
      A.appTop ((Scheme.ΓSpecIso S).inv (φ x)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply _ (Spec.map φ).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

/-- Two maps into the spectrum of a conormal algebra agree when they agree over the coefficient
ring and on the degree-one classes.
Source: Mathlib, `AlgebraicGeometry.ext_of_isAffine`; theorem `a3b3_conormalAlg_ringHom_ext`. -/
theorem a3b3_conormal_hom_ext {R : CommRingCat.{u}} (J : Ideal R) {T : Scheme.{u}}
    (a b : T ⟶ Spec (CommRingCat.of (a3b3_conormalAlg J)))
    (h₁ : a ≫ Spec.map (CommRingCat.ofHom (algebraMap R (a3b3_conormalAlg J))) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R (a3b3_conormalAlg J))))
    (h₂ : ∀ x : J, a.appTop ((Scheme.ΓSpecIso _).inv (a3b3_conormalι J x)) =
      b.appTop ((Scheme.ΓSpecIso _).inv (a3b3_conormalι J x))) : a = b := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
  ext1
  refine a3b3_conormalAlg_ringHom_ext J ?_ h₂
  intro r
  exact congrArg (fun g => g.hom r) (a3b2_SpecMap_appTop _ a b h₁)


/-! ## Ring-level identities -/

/-- The cone quotient on scalars.
Source: Mathlib, `AlgEquiv.commutes`; definition `a3b2_coneQuotient`. -/
theorem a3b3_coneQuotient_algebraMap {R : Type*} [CommRing R] (J : Ideal R) (r : R) :
    a3b2_coneQuotient J (algebraMap R _ r) = algebraMap R (a3cc3_normalConeRing J) r :=
  (a3b1_specialFiberAlgEquiv R J).commutes r

/-- The cone quotient sends `a/t` to the degree-one class of `a`.
Source: Fulton, *Intersection Theory*, second edition, §§4.1 and 5.1, p. 88. -/
theorem a3b3_coneQuotient_fractionGenerator {R : Type*} [CommRing R] (J : Ideal R) (a : J) :
    a3b2_coneQuotient J (a3b1_fractionGenerator R J a) =
      a3b1_coneMonomial R J 1 ⟨a.val, by simpa only [pow_one] using a.property⟩ := by
  apply a3b1_normalConeToSpecialFiber_injective R J
  rw [a3b1_normalConeToSpecialFiber_monomial_one]
  change (a3b1_specialFiberAlgEquiv R J).symm
    ((a3b1_specialFiberAlgEquiv R J)
      (Ideal.Quotient.mk _ (a3b1_fractionGenerator R J a))) = _
  exact (a3b1_specialFiberAlgEquiv R J).symm_apply_apply _

/-- The functorial map of extended Rees algebras sends `a/t` to `φ(a)/t`.
Source: Mathlib, `AddMonoidAlgebra.mapRingHom_single`. -/
theorem a3b3_deformationMap_fractionGenerator {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map φ ≤ J) (a : I) :
    a3b2_deformationMap φ I J h (a3b1_fractionGenerator R I a) =
      a3b1_fractionGenerator S J ⟨φ a, h (Ideal.mem_map_of_mem φ a.2)⟩ := by
  apply Subtype.ext
  change AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.C a.val * LaurentPolynomial.T (-1)) =
    LaurentPolynomial.C (φ a.val) * LaurentPolynomial.T (-1)
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

/-- The cone quotient composed with the canonical surjection on degree-one classes.
Source: theorems `a3b3_conormalToCone_ι` and `a3b3_coneQuotient_fractionGenerator`. -/
theorem a3b3_conormalToCone_ι_eq {R : Type*} [CommRing R] (J : Ideal R) (a : J) :
    a3b3_conormalToCone J (a3b3_conormalι J a) =
      a3b2_coneQuotient J (a3b1_fractionGenerator R J a) := by
  rw [a3b3_conormalToCone_ι, a3b3_coneQuotient_fractionGenerator]


/-- On scalars, the canonical surjection to the cone agrees with the cone quotient.
Source: theorems `a3b3_conormalToCone_algebraMap` and `a3b3_coneQuotient_algebraMap`. -/
theorem a3b3_conormalToCone_comp_algebraMap {R : Type*} [CommRing R] (J : Ideal R) :
    (a3b3_conormalToCone J).comp (algebraMap R (a3b3_conormalAlg J)) =
      (a3b2_coneQuotient J).comp (algebraMap R (a3cc3_deformationAlgebra J)) :=
  RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, a3b3_conormalToCone_algebraMap,
      a3b3_coneQuotient_algebraMap]

/-- The cone quotient kills the parameter.
Source: definition `a3cc3_specialFiber` (the quotient by `t`). -/
theorem a3b3_coneQuotient_parameter {R : Type*} [CommRing R] (J : Ideal R) :
    a3b2_coneQuotient J (a3cc3_parameter J) = 0 := by
  change (a3b1_specialFiberAlgEquiv R J) (Ideal.Quotient.mk _ (a3cc3_parameter J)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero]

/-- The cone quotient is surjective.
Source: Mathlib, `Ideal.Quotient.mk_surjective`. -/
theorem a3b3_coneQuotient_surjective {R : Type*} [CommRing R] (J : Ideal R) :
    Function.Surjective (a3b2_coneQuotient J) :=
  (a3b1_specialFiberAlgEquiv R J).surjective.comp Ideal.Quotient.mk_surjective

/-- The canonical map `Sym(I/I²) → gr_I` is surjective: `gr_I` is generated over `R` by the
degree-one classes, the images of the `a/t`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.7.1; Mathlib,
`Algebra.adjoin_induction`. -/
theorem a3b3_conormalToCone_surjective {R : Type*} [CommRing R] (J : Ideal R) :
    Function.Surjective (a3b3_conormalToCone J) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := a3b3_coneQuotient_surjective J y
  change a3b2_coneQuotient J ⟨x, hx⟩ ∈ (a3b3_conormalToCone J).range
  induction hx using Algebra.adjoin_induction with
  | mem x hmem =>
    rcases hmem with h | ⟨a, ha, rfl⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [show (⟨LaurentPolynomial.T 1, _⟩ : a3cc3_deformationAlgebra J) = a3cc3_parameter J
        from rfl, a3b3_coneQuotient_parameter]
      exact zero_mem _
    · refine ⟨a3b3_conormalι J ⟨a, ha⟩, ?_⟩
      rw [a3b3_conormalToCone_ι_eq]
      rfl
  | algebraMap r =>
    refine ⟨algebraMap R _ r, ?_⟩
    rw [a3b3_conormalToCone_algebraMap]
    exact (a3b3_coneQuotient_algebraMap J r).symm
  | add x y hx hy ihx ihy =>
    change a3b2_coneQuotient J (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _
    rw [(a3b2_coneQuotient J).map_add]
    exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    convert mul_mem ihx ihy using 1
    rw [← (a3b2_coneQuotient J).map_mul]
    rfl

/-! ## The pieces of the embedding -/

section pieces
variable (D : A3b2Deformation k X p I) (H : (a3b3_normalDiagramMap X I).Coequifibered)

/-- The part of the zero fibre over an affine open of `X`. -/
abbrev a3b3_zeroOpen (U : X.affineOpens) : (a3b2_zeroFibre D).Opens :=
  (pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)

/-- The chart of the zero fibre over an affine open, from A3-B2 statement 5. -/
def a3b3_coneChart (U : X.affineOpens) :
    (a3b3_zeroOpen D U).toScheme ≅ Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))) :=
  (a3b2_zeroFibre_cone' D U).choose

theorem a3b3_coneChart_spec (U : X.affineOpens) :
    (a3b3_coneChart D U).hom ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
      a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom :=
  (a3b2_zeroFibre_cone' D U).choose_spec

/-- The embedding over an affine open: the cone chart, the canonical surjection and the chart of the
normal bundle. -/
def a3b3_embedPiece (U : X.affineOpens) : (a3b3_zeroOpen D U).toScheme ⟶ a3b3_normalBundle X I H :=
  (a3b3_coneChart D U).hom ≫ Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
    a3b3_normalChart X I H U

/-- The chart of the normal bundle lies over the affine open.
Source: theorem `a3b3_glueChart_toBase`. -/
theorem a3b3_normalChart_proj (U : X.affineOpens) :
    a3b3_normalChart X I H U ≫ a3b3_normalBundleProj X I H =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U)))) ≫
        U.2.fromSpec :=
  a3b3_glueChart_toBase H (⟨U.1, U.2⟩ : X.AffineZariskiSite)

theorem a3b3_embedPiece_proj (U : X.affineOpens) :
    a3b3_embedPiece D H U ≫ a3b3_normalBundleProj X I H =
      (a3b3_zeroOpen D U).ι ≫ pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
  rw [a3b3_embedPiece, Category.assoc, Category.assoc, a3b3_normalChart_proj,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, a3b3_conormalToCone_comp_algebraMap,
    CommRingCat.ofHom_comp, Spec.map_comp_assoc, ← Category.assoc, a3b3_coneChart_spec,
    Category.assoc, ← a3b2_ι_toX, a3b2_zeroFibreRestrict, ← Category.assoc, morphismRestrict_ι,
    Category.assoc]


variable {W U : X.affineOpens}

theorem a3b3_zeroOpen_mono (h : W.1 ≤ U.1) : a3b3_zeroOpen D W ≤ a3b3_zeroOpen D U :=
  (pullback.fst D.toLine (a3b2_point k 0)).preimage_mono (D.toX.preimage_mono h)

/-- Restriction of the zero fibre charts to a smaller affine open.
Source: theorem `a3b3_chart_restrict`. -/
theorem a3b3_zeroFibreRestrict_chart (h : W ≤ U) :
    (a3b2_zeroFibre D).homOfLE (a3b3_zeroOpen_mono D (show W.1 ≤ U.1 from h)) ≫
        a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom =
      a3b2_zeroFibreRestrict D W ≫ (D.chart W).hom ≫ Spec.map (CommRingCat.ofHom
        (a3b2_deformationMap (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
          (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h))) := by
  rw [← a3b3_chart_restrict D h, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (D.toX ⁻¹ᵁ U.1).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
    a3b2_zeroFibreRestrict, a3b2_zeroFibreRestrict, morphismRestrict_ι, morphismRestrict_ι,
    Scheme.homOfLE_ι_assoc]


/-- The pieces of the embedding are compatible with restriction to a basic open.
Source: theorems `a3b3_conormal_hom_ext`, `a3b3_glueChart_restrict` and
`a3b3_zeroFibreRestrict_chart`. -/
theorem a3b3_embedPiece_restrict
    (f : a3b2_site W ⟶ a3b2_site U) :
    (a3b2_zeroFibre D).homOfLE (a3b3_zeroOpen_mono (W := W) (U := U) D
        (Scheme.AffineZariskiSite.toOpens_mono f.le)) ≫ a3b3_embedPiece D H U =
      a3b3_embedPiece D H W := by
  have h : W ≤ U := Scheme.AffineZariskiSite.toOpens_mono f.le
  set ρ := (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
  have hc : a3b3_normalChart X I H W = Spec.map (CommRingCat.ofHom (a3b3_conormalMap
      ρ (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h))) ≫ a3b3_normalChart X I H U :=
    a3b3_glueChart_restrict H f
  set δ := a3b2_deformationMap ρ (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h)
  set ι := (a3b2_zeroFibre D).homOfLE (a3b3_zeroOpen_mono D (show W.1 ≤ U.1 from h))
  have hQ := a3b3_zeroFibreRestrict_chart D h
  have hU := a3b3_coneChart_spec D U
  have hW := a3b3_coneChart_spec D W
  rw [a3b3_embedPiece, a3b3_embedPiece, hc]
  suffices key : ι ≫ (a3b3_coneChart D U).hom ≫
      Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) =
      (a3b3_coneChart D W).hom ≫ Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal W))) ≫
        Spec.map (CommRingCat.ofHom (a3b3_conormalMap ρ (I.ideal U) (I.ideal W)
          (a3b3_res_ideal_le I h))) by
    rw [reassoc_of% key]
  apply a3b3_conormal_hom_ext (I.ideal U)
  · have E0 : CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U))) ≫
        CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U)) =
        CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U))) ≫
          CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U)) := by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        a3b3_conormalToCone_comp_algebraMap]
    have E1 : CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U))) ≫
        CommRingCat.ofHom (a3b3_conormalMap ρ (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h)) ≫
          CommRingCat.ofHom (a3b3_conormalToCone (I.ideal W)) =
        CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U))) ≫
          CommRingCat.ofHom δ ≫ CommRingCat.ofHom (a3b2_coneQuotient (I.ideal W)) := by
      ext r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        a3b3_conormalMap_algebraMap, a3b3_conormalToCone_algebraMap, δ,
        a3b2_deformationMap_algebraMap, a3b3_coneQuotient_algebraMap]
    calc ι ≫ (a3b3_coneChart D U).hom ≫
          Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U))))
        = ι ≫ (a3b3_coneChart D U).hom ≫ Spec.map
          (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3b3_conormalAlg (I.ideal U))) ≫
            CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) := by
          rw [Spec.map_comp]
      _ = (ι ≫ a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra
            (I.ideal U)))) := by
          rw [E0, Spec.map_comp, ← hU]
          simp only [Category.assoc]
      _ = (a3b2_zeroFibreRestrict D W ≫ (D.chart W).hom) ≫ Spec.map
          (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U))) ≫
            CommRingCat.ofHom δ) := by
          rw [hQ, Spec.map_comp]
          simp only [Category.assoc]
      _ = (a3b3_coneChart D W).hom ≫ Spec.map
          (CommRingCat.ofHom (algebraMap Γ(X, U.1) (a3cc3_deformationAlgebra (I.ideal U))) ≫
            CommRingCat.ofHom δ ≫ CommRingCat.ofHom (a3b2_coneQuotient (I.ideal W))) := by
          rw [← hW, Spec.map_comp, Spec.map_comp, Spec.map_comp]
          simp only [Category.assoc]
      _ = _ := by
          rw [← E1, Spec.map_comp, Spec.map_comp]
          simp only [Category.assoc]
  · intro x
    have e1 : a3b3_conormalMap ρ (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h)
        (a3b3_conormalι (I.ideal U) x) = a3b3_conormalι (I.ideal W)
          ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩ :=
      a3b3_conormalMap_ι _ _ _ _ x
    have e2 : δ (a3b1_fractionGenerator _ _ x) = a3b1_fractionGenerator _ (I.ideal W)
        ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩ :=
      a3b3_deformationMap_fractionGenerator _ _ _ _ x
    have L1 := a3b3_appTop_SpecMap (ι ≫ (a3b3_coneChart D U).hom)
      (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) (a3b3_conormalι (I.ideal U) x)
    have L2 := a3b3_appTop_SpecMap (ι ≫ (a3b3_coneChart D U).hom)
      (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) (a3b1_fractionGenerator _ _ x)
    have e3 : (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) (a3b3_conormalι (I.ideal U) x) =
        (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) (a3b1_fractionGenerator _ _ x) :=
      a3b3_conormalToCone_ι_eq _ x
    simp only [Category.assoc] at L2
    simp only [hU] at L2
    simp only [Category.assoc] at L1
    simp only [e3, ← L2] at L1
    have R1 := a3b3_appTop_SpecMap ((a3b3_coneChart D W).hom ≫
      Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal W))))
      (CommRingCat.ofHom (a3b3_conormalMap ρ (I.ideal U) (I.ideal W) (a3b3_res_ideal_le I h)))
      (a3b3_conormalι (I.ideal U) x)
    have e1' : (CommRingCat.ofHom (a3b3_conormalMap ρ (I.ideal U) (I.ideal W)
        (a3b3_res_ideal_le I h))) (a3b3_conormalι (I.ideal U) x) = a3b3_conormalι (I.ideal W)
          ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩ := e1
    simp only [Category.assoc, e1'] at R1
    have R2 := a3b3_appTop_SpecMap (a3b3_coneChart D W).hom
      (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal W)))
      (a3b3_conormalι (I.ideal W) ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩)
    have e3' : (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal W))) (a3b3_conormalι (I.ideal W)
        ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩) =
        (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal W))) (a3b1_fractionGenerator _ (I.ideal W)
          ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩) :=
      a3b3_conormalToCone_ι_eq _ _
    simp only [e3'] at R2
    have R3 := a3b3_appTop_SpecMap (a3b3_coneChart D W).hom
      (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal W))) (a3b1_fractionGenerator _ (I.ideal W)
          ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩)
    simp only [hW] at R3
    have R4 := a3b3_appTop_SpecMap (a3b2_zeroFibreRestrict D W ≫ (D.chart W).hom)
      (CommRingCat.ofHom δ) (a3b1_fractionGenerator _ _ x)
    have e2' : (CommRingCat.ofHom δ) (a3b1_fractionGenerator _ _ x) = a3b1_fractionGenerator _
        (I.ideal W) ⟨ρ x, a3b3_res_ideal_le I h (Ideal.mem_map_of_mem ρ x.2)⟩ := e2
    simp only [e2', Category.assoc, ← hQ] at R4
    simp only [L1, R1, R2, ← R3, ← R4]
    rfl


/-- The parts of the zero fibre over the affine opens of `X` cover it.
Source: Mathlib, `AlgebraicGeometry.iSup_affineOpens_eq_top`. -/
theorem a3b3_zeroOpen_cover :
    TopologicalSpace.IsOpenCover fun U : X.affineOpens => a3b3_zeroOpen D U := by
  change ⨆ U : X.affineOpens, (pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1) = ⊤
  rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
  rfl

/-- The pieces of the embedding agree on overlaps: both restrict to the piece over a common basic
open.
Source: theorem `a3b3_embedPiece_restrict`; Mathlib, `exists_basicOpen_le_affine_inter`. -/
theorem a3b3_embedPiece_glue (U V : X.affineOpens) :
    pullback.fst (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι ≫ a3b3_embedPiece D H U =
      pullback.snd (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι ≫ a3b3_embedPiece D H V := by
  set P := pullback (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι
  set ρ : P ⟶ X := pullback.fst _ _ ≫ (a3b3_zeroOpen D U).ι ≫
    pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX
  let S := {W : X.affineOpens // a3b2_site W ≤ a3b2_site U ∧ a3b2_site W ≤ a3b2_site V}
  have hcov : TopologicalSpace.IsOpenCover fun W : S => ρ ⁻¹ᵁ W.1.1 := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
    have hU : ρ x ∈ U.1 := by
      change (pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX)
        ((a3b3_zeroOpen D U).ι (pullback.fst (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι x)) ∈ U.1
      exact (pullback.fst (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι x).2
    have hV : ρ x ∈ V.1 := by
      have e : ρ = pullback.snd _ _ ≫ (a3b3_zeroOpen D V).ι ≫
          pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
        simp only [ρ, pullback.condition_assoc]
      rw [e]
      exact (pullback.snd (a3b3_zeroOpen D U).ι (a3b3_zeroOpen D V).ι x).2
    obtain ⟨f, g, e, hx⟩ := exists_basicOpen_le_affine_inter U.2 V.2 (ρ x) ⟨hU, hV⟩
    let W : X.affineOpens := ⟨X.basicOpen f, U.2.basicOpen f⟩
    have hW : W ∈ {W : X.affineOpens | a3b2_site W ≤ a3b2_site U ∧ a3b2_site W ≤ a3b2_site V} :=
      ⟨⟨f, rfl⟩, ⟨g, e.symm⟩⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW⟩, hx⟩
  refine Scheme.Cover.hom_ext (P.openCoverOfIsOpenCover _ hcov) _ _ fun (W : S) => ?_
  change (ρ ⁻¹ᵁ W.1.1).ι ≫ _ = (ρ ⁻¹ᵁ W.1.1).ι ≫ _
  have fU : a3b2_site W.1 ⟶ a3b2_site U := homOfLE W.2.1
  have fV : a3b2_site W.1 ⟶ a3b2_site V := homOfLE W.2.2
  set m := (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.fst _ _ ≫ (a3b3_zeroOpen D U).ι
  have hm : Set.range m ⊆ Set.range (a3b3_zeroOpen D W.1).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact y.2
  let ℓ := IsOpenImmersion.lift (a3b3_zeroOpen D W.1).ι m hm
  have hℓ : ℓ ≫ (a3b3_zeroOpen D W.1).ι = m := IsOpenImmersion.lift_fac _ _ _
  have h1 : (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.fst _ _ = ℓ ≫ (a3b2_zeroFibre D).homOfLE
      (a3b3_zeroOpen_mono (W := W.1) (U := U) D
        (Scheme.AffineZariskiSite.toOpens_mono fU.le)) := by
    rw [← cancel_mono (a3b3_zeroOpen D U).ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, hℓ]
  have h2 : (ρ ⁻¹ᵁ W.1.1).ι ≫ pullback.snd _ _ = ℓ ≫ (a3b2_zeroFibre D).homOfLE
      (a3b3_zeroOpen_mono (W := W.1) (U := V) D
        (Scheme.AffineZariskiSite.toOpens_mono fV.le)) := by
    rw [← cancel_mono (a3b3_zeroOpen D V).ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, hℓ, ← pullback.condition]
  rw [← Category.assoc, h1, Category.assoc, a3b3_embedPiece_restrict D H fU,
    ← Category.assoc, h2, Category.assoc, a3b3_embedPiece_restrict D H fV]

/-- The open cover of the zero fibre by its parts over the affine opens of `X`. -/
abbrev a3b3_zeroOpenCover : (a3b2_zeroFibre D).OpenCover :=
  (a3b2_zeroFibre D).openCoverOfIsOpenCover _ (a3b3_zeroOpen_cover D)

/-- The embedding of the zero fibre into the normal bundle, glued from the pieces.
Source: Fulton, *Intersection Theory*, second edition, §§4.1, 5.1 and Appendix B.7.1; theorem
`a3b3_embedPiece_glue`. -/
def a3b3_coneEmbed : a3b2_zeroFibre D ⟶ a3b3_normalBundle X I H :=
  (a3b3_zeroOpenCover D).glueMorphisms (fun U => a3b3_embedPiece D H U)
    (fun U V => a3b3_embedPiece_glue D H U V)

theorem a3b3_ι_coneEmbed (U : X.affineOpens) :
    (a3b3_zeroOpen D U).ι ≫ a3b3_coneEmbed D H = a3b3_embedPiece D H U :=
  Scheme.Cover.ι_glueMorphisms (a3b3_zeroOpenCover D) _ _ U

theorem a3b3_coneEmbed_proj :
    a3b3_coneEmbed D H ≫ a3b3_normalBundleProj X I H =
      pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
  refine Scheme.Cover.hom_ext (a3b3_zeroOpenCover D) _ _ fun (U : X.affineOpens) => ?_
  change (a3b3_zeroOpen D U).ι ≫ _ = (a3b3_zeroOpen D U).ι ≫ _
  rw [← Category.assoc, a3b3_ι_coneEmbed, a3b3_embedPiece_proj]

instance a3b3_normalChart_isOpenImmersion (U : X.affineOpens) :
    IsOpenImmersion (a3b3_normalChart X I H U) :=
  (Scheme.AffineZariskiSite.relativeGluingData H).cover.map_prop _

/-- The chart of the normal bundle over an affine open has image the preimage of the open.
Source: Mathlib, `Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι`. -/
theorem a3b3_normalChart_range (U : X.affineOpens) :
    Set.range (a3b3_normalChart X I H U) =
      Set.range (a3b3_normalBundleProj X I H ⁻¹ᵁ U.1).ι := by
  rw [Scheme.Opens.range_ι]
  have := (Scheme.AffineZariskiSite.relativeGluingData H).preimage_toBase_eq_range_ι
    (⟨U.1, U.2⟩ : X.AffineZariskiSite)
  change _ = (Scheme.AffineZariskiSite.relativeGluingData H).toBase ⁻¹' (U.1 : Set X)
  rw [← Scheme.Opens.range_ι U.1]
  exact this.symm

/-- The embedding is a closed immersion: over the chart of each affine open it is the spectrum of
the canonical surjection `Sym(I/I²) → gr_I`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.7.1; Mathlib,
`AlgebraicGeometry.IsClosedImmersion.spec_of_surjective`. -/
theorem a3b3_coneEmbed_isClosedImmersion : IsClosedImmersion (a3b3_coneEmbed D H) := by
  have hsup : ⨆ U : X.affineOpens, a3b3_normalBundleProj X I H ⁻¹ᵁ U.1 = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) _ hsup fun U => ?_
  have e : a3b3_coneEmbed D H ⁻¹ᵁ (a3b3_normalBundleProj X I H ⁻¹ᵁ U.1) = a3b3_zeroOpen D U := by
    rw [← Scheme.Hom.comp_preimage, a3b3_coneEmbed_proj]
    rfl
  have h : a3b3_coneEmbed D H ∣_ (a3b3_normalBundleProj X I H ⁻¹ᵁ U.1) =
      ((a3b2_zeroFibre D).isoOfEq e).hom ≫ (a3b3_coneChart D U).hom ≫
        Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
          (IsOpenImmersion.isoOfRangeEq (a3b3_normalChart X I H U) _
            (a3b3_normalChart_range H U)).hom := by
    rw [← cancel_mono (a3b3_normalBundleProj X I H ⁻¹ᵁ U.1).ι, morphismRestrict_ι,
      Category.assoc, Category.assoc, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    change _ = _ ≫ a3b3_embedPiece D H U
    rw [← a3b3_ι_coneEmbed, Scheme.isoOfEq_hom_ι_assoc]
  rw [h]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U)))) :=
    IsClosedImmersion.spec_of_surjective _ (a3b3_conormalToCone_surjective _)
  infer_instance

end pieces

end HodgeLean.Adapters
