module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyLocal

@[expose] public section

/-! # Local classifying morphisms into the glued scheme agree (A2u-2P round 2, step U-glue)

Tools for step U-glue, the gluing of the local classifying morphisms of an object into the glued
scheme `(gluingData hn hQ hn' hM).glued`:
* `hom_ext_of_forall_openImmersion`: morphisms of schemes that agree on an open neighbourhood of
  every point are equal;
* `exists_preimage_of_isPullback`: points of a pullback square over compatible points;
* `exists_openImmersion_specMap_of_mem`, `exists_openImmersion_specMap_subset`: charts
  `Spec R ⟶ Spec S` inside, or mapping into, a given open;
* `IsLocalPullbackHom.of_comp`: cancellation of base-change morphisms;
* `IsLocalPullbackHom.exists_lift`: a base-change morphism factors through a base-change morphism
  over a factor of its base;
* `comp_colimitι_eq`: two base-change morphisms into pieces over the same point of `M` give the
  same morphism into the glued scheme (rigidity).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Morphisms of schemes that agree on an open neighbourhood of every point are equal. Source: Mathlib
`AlgebraicGeometry.Scheme.Cover.hom_ext` and `AlgebraicGeometry.Scheme.Cover.mkOfCovers` (checked
against Mathlib source). Source: Hartshorne, *Algebraic Geometry* (1977), §II.2, Exercise 2.12 (citation
not checked against the text). -/
theorem hom_ext_of_forall_openImmersion {X Y : Scheme.{0}} (f₁ f₂ : X ⟶ Y)
    (H : ∀ x : X, ∃ (V : Scheme.{0}) (ι : V ⟶ X), IsOpenImmersion ι ∧ x ∈ Set.range ι ∧
      ι ≫ f₁ = ι ≫ f₂) : f₁ = f₂ := by
  choose V ι hι hx h using H
  exact Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers X V ι (fun x ↦ ⟨x, hx x⟩) hι) f₁ f₂
    (fun x ↦ h x)

/-- Over compatible points of the two legs of a pullback square of schemes there is a point of its
corner.
Source: Mathlib `AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback` and
`CategoryTheory.IsPullback.isoPullback_inv_fst` (checked against Mathlib source). -/
theorem exists_preimage_of_isPullback {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y) (hxy : f x = g y) :
    ∃ z : P, fst z = x ∧ snd z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
    exact hz₁
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd]
    exact hz₂

/-- Every point of an open `V` of `Spec S` lies in an affine open `Spec R ⟶ Spec S` (an open
immersion `Spec φ`) contained in `V`.
Source: Mathlib `AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset` and
`AlgebraicGeometry.Spec.map_preimage` (checked against Mathlib source). -/
theorem exists_openImmersion_specMap_of_mem {S : Type} [CommRing S]
    (V : (Spec (CommRingCat.of S)).Opens) (x : Spec (CommRingCat.of S)) (hx : x ∈ V) :
    ∃ (R : Type) (_ : CommRing R) (φ : S →+* R),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      Set.range (Spec.map (CommRingCat.ofHom φ)) ⊆ V := by
  obtain ⟨R, f, hf, hxf, hfV⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have hφ : Spec.map (CommRingCat.ofHom (Spec.preimage f).hom) = f := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨R, inferInstance, (Spec.preimage f).hom, ?_, ?_, ?_⟩
  · rw [hφ]
    exact hf
  · rw [hφ]
    exact hxf
  · rw [hφ]
    exact hfV

/-- Every point of `Spec S` whose image under `q : Spec S ⟶ Y` lies in an open `V` lies in an affine
open `Spec R ⟶ Spec S` (an open immersion `Spec φ`) whose image under `q` lies in `V`.
Source: Mathlib `AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset` and
`AlgebraicGeometry.Spec.map_preimage` (checked against Mathlib source). -/
theorem exists_openImmersion_specMap_subset {S : Type} [CommRing S] {Y : Scheme.{0}}
    (q : Spec (CommRingCat.of S) ⟶ Y) (V : Y.Opens) (x : Spec (CommRingCat.of S))
    (hx : q x ∈ V) :
    ∃ (R : Type) (_ : CommRing R) (φ : S →+* R),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      Set.range (Spec.map (CommRingCat.ofHom φ) ≫ q) ⊆ V := by
  obtain ⟨R, _, φ, hφ, hxφ, hV⟩ := exists_openImmersion_specMap_of_mem (q ⁻¹ᵁ V) x hx
  refine ⟨R, inferInstance, φ, hφ, hxφ, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact hV ⟨y, rfl⟩

/-- A base-change morphism along an open immersion `Spec φ` is an open immersion.
Source: Mathlib `CategoryTheory.MorphismProperty.of_isPullback` (checked against Mathlib source). -/
theorem isOpenImmersion_of_isLocalPullbackHom {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    {φ : S →+* S'} {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    {c : u'.A ⟶ u.A} (h : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u u' c)
    (hφ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))) : IsOpenImmersion c :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.fst.flip hφ

/-- **Cancellation of base-change morphisms.** If `c` and `e ≫ c` are base-change morphisms along
`σ` and `τ ≫ σ`, and `e` lies over `τ`, then `e` is a base-change morphism along `τ`. Source:
Mathlib `CategoryTheory.IsPullback.of_right` (checked against Mathlib source); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `Polarisation.LocIsoOnBase.pullback_of_comp_eq` and
`Polarisation.LocIsoOnBase.equivalence` (checked against source). Source: Hartshorne, *Algebraic
Geometry* (1977), Thm. II.3.3, Step 2 (citation not checked against the text). -/
theorem IsLocalPullbackHom.of_comp {g d n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S']
    [CommRing S''] {σ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    {τ : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S')}
    {u : PolarisedAbelianScheme g d n S} {v : PolarisedAbelianScheme g d n S'}
    {w : PolarisedAbelianScheme g d n S''} {c : v.A ⟶ u.A} {e : w.A ⟶ v.A}
    (h : IsLocalPullbackHom σ u v c) (h' : IsLocalPullbackHom (τ ≫ σ) u w (e ≫ c))
    (he : e ≫ v.f = w.f ≫ τ) : IsLocalPullbackHom τ v w e := by
  obtain ⟨hc, hmul, hP, hpol⟩ := h
  obtain ⟨hc', hmul', hP', hpol'⟩ := h'
  refine ⟨IsPullback.of_right hc' he hc, fun t' x y ↦ ?_, fun i ↦ ?_, ?_⟩
  · apply hc.hom_ext
    · rw [Category.assoc, hmul' t' x y, hmul (t' ≫ τ)]
      exact mul_val_congr u.L (Category.assoc _ _ _).symm _ _ _ _ (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm
    · rw [Category.assoc, he, ← Category.assoc, (w.L.mul t' x y).2]
      exact (v.L.mul (t' ≫ τ) _ _).2.symm
  · apply hc.hom_ext
    · simp only [Category.assoc]
      rw [hP' i, hP i, Category.assoc]
    · simp only [Category.assoc]
      rw [he, (v.P i).2, ← Category.assoc, (w.P i).2]
      simp only [Category.id_comp, Category.comp_id]
  · have h1 := Polarisation.LocIsoOnBase.pullback_of_comp_eq w.f e τ he hpol
    exact (Polarisation.LocIsoOnBase.equivalence w.f).trans
      ((Polarisation.LocIsoOnBase.equivalence w.f).symm h1)
      ((Polarisation.LocIsoOnBase.equivalence w.f).trans
        (locIsoOnBase_of_iso w.f ((Scheme.Modules.pullbackComp e c).app u.pol)) hpol')

/-- A base-change morphism `κ` along `l ≫ σ` factors through a base-change morphism `c` along `σ`,
by a base-change morphism along `l`.
Source: Mathlib `CategoryTheory.IsPullback.lift` (checked against Mathlib source); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback` (checked against
source). -/
theorem IsLocalPullbackHom.exists_lift {g d n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S']
    [CommRing S''] {σ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)}
    {u : PolarisedAbelianScheme g d n S} {v : PolarisedAbelianScheme g d n S'}
    {w : PolarisedAbelianScheme g d n S''} {c : v.A ⟶ u.A} {κ : w.A ⟶ u.A}
    (l : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S'))
    (h : IsLocalPullbackHom σ u v c) (hκ : IsLocalPullbackHom (l ≫ σ) u w κ) :
    ∃ k : w.A ⟶ v.A, k ≫ c = κ ∧ IsLocalPullbackHom l v w k := by
  have hw : κ ≫ u.f = (w.f ≫ l) ≫ σ := by
    rw [hκ.fst.w, Category.assoc]
  refine ⟨h.fst.lift κ (w.f ≫ l) hw, h.fst.lift_fst _ _ _, ?_⟩
  refine h.of_comp ?_ (h.fst.lift_snd _ _ _)
  rw [h.fst.lift_fst]
  exact hκ

section Agreement

variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}

/-- **Agreement of local classifying morphisms.** Two base-change morphisms from `Y` into the pieces
over affine opens `U₁`, `U₂`, along bases that agree in `M`, give the same morphism into the glued
scheme. On a chart of `Y` over an affine open `W ≤ U₁ ⊓ U₂` both factor through the piece over `W`
by base-change morphisms, which agree by rigidity. Source: FLT port of
anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (rigidity, checked
against source); Mathlib `CategoryTheory.Limits.colimit.w` (checked against Mathlib source). Source:
Mumford et al., *Geometric Invariant Theory*, 3rd ed. (1994), Ch. 7, §1 (citation not checked
against the text). -/
theorem comp_colimitι_eq (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {R : Type} [CommRing R] (Y : PolarisedAbelianScheme g d n R) {U₁ U₂ : M.affineOpens}
    {σ₁ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of Γ(M, U₁.1))}
    {σ₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of Γ(M, U₂.1))}
    (hσ : σ₁ ≫ U₁.2.fromSpec = σ₂ ≫ U₂.2.fromSpec)
    {a : Y.A ⟶ (piece hM U₁).val.A} {b : Y.A ⟶ (piece hM U₂).val.A}
    (ha : IsLocalPullbackHom σ₁ (piece hM U₁).val Y a)
    (hb : IsLocalPullbackHom σ₂ (piece hM U₂).val Y b) :
    a ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₁ =
      b ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₂ := by
  apply hom_ext_of_forall_openImmersion
  intro z
  have hz₁ : (σ₁ ≫ U₁.2.fromSpec) (Y.f z) ∈ U₁.1 := by
    rw [Scheme.Hom.comp_apply]
    exact U₁.2.range_fromSpec.subset ⟨_, rfl⟩
  have hz₂ : (σ₁ ≫ U₁.2.fromSpec) (Y.f z) ∈ U₂.1 := by
    rw [hσ, Scheme.Hom.comp_apply]
    exact U₂.2.range_fromSpec.subset ⟨_, rfl⟩
  obtain ⟨W', hW', hzW, hWle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp M.isBasis_affineOpens
    (show (σ₁ ≫ U₁.2.fromSpec) (Y.f z) ∈ U₁.1 ⊓ U₂.1 from ⟨hz₁, hz₂⟩)
  let W : M.affineOpens := ⟨W', hW'⟩
  have hW₁ : W.1 ≤ U₁.1 := hWle.trans inf_le_left
  have hW₂ : W.1 ≤ U₂.1 := hWle.trans inf_le_right
  obtain ⟨R₃, _, φ₃, hφ₃, hx₃, hr₃⟩ :=
    exists_openImmersion_specMap_subset (σ₁ ≫ U₁.2.fromSpec) W.1 (Y.f z) hzW
  obtain ⟨ψ₃, hψ₃⟩ := exists_ringHom_comp_fromSpec _ W hr₃
  obtain ⟨Y₃, hY₃⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ₃ Y
  obtain ⟨c₃, hc₃⟩ := isLocalPullbackHom_of_isPullback hY₃
  obtain ⟨v, hv⟩ := hx₃
  obtain ⟨z₃, hz₃, -⟩ := exists_preimage_of_isPullback hc₃.fst z v hv.symm
  refine ⟨Y₃.A, c₃, isOpenImmersion_of_isLocalPullbackHom hc₃ hφ₃, ⟨z₃, hz₃⟩, ?_⟩
  have : IsOpenImmersion U₁.2.fromSpec := by
    delta IsAffineOpen.fromSpec
    infer_instance
  have : IsOpenImmersion U₂.2.fromSpec := by
    delta IsAffineOpen.fromSpec
    infer_instance
  have hbase₁ : Spec.map (CommRingCat.ofHom ψ₃) ≫ Spec.map (M.presheaf.map (homOfLE hW₁).op) =
      Spec.map (CommRingCat.ofHom φ₃) ≫ σ₁ := by
    rw [← cancel_mono U₁.2.fromSpec, Category.assoc, U₁.2.map_fromSpec W.2 (homOfLE hW₁).op,
      Category.assoc, ← hψ₃]
  have hbase₂ : Spec.map (CommRingCat.ofHom ψ₃) ≫ Spec.map (M.presheaf.map (homOfLE hW₂).op) =
      Spec.map (CommRingCat.ofHom φ₃) ≫ σ₂ := by
    rw [← cancel_mono U₂.2.fromSpec, Category.assoc, U₂.2.map_fromSpec W.2 (homOfLE hW₂).op,
      Category.assoc, ← hσ, ← hψ₃]
  obtain ⟨k₁, hk₁, hk₁'⟩ := (transition_spec hQ hM hW₁).exists_lift (Spec.map (CommRingCat.ofHom ψ₃))
    ((ha.comp hc₃).congr_base hbase₁.symm)
  obtain ⟨k₂, hk₂, hk₂'⟩ := (transition_spec hQ hM hW₂).exists_lift (Spec.map (CommRingCat.ofHom ψ₃))
    ((hb.comp hc₃).congr_base hbase₂.symm)
  have hn₃ : IsUnit ((n : ℕ) : R₃) :=
    isUnit_natCast_of_spec_hom (Spec.map (CommRingCat.ofHom ψ₃) ≫ W.2.fromSpec ≫ πM) hn'
  have hk : k₁ = k₂ := isLocalPullbackHom_unique hn ψ₃ hn₃ hk₁' hk₂'
  have hw₁ : transition hQ hM hW₁ ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₁ =
      colimit.ι (gluingData hn hQ hn' hM).functor W :=
    colimit.w (gluingData hn hQ hn' hM).functor (homOfLE (show W ≤ U₁ from hW₁))
  have hw₂ : transition hQ hM hW₂ ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₂ =
      colimit.ι (gluingData hn hQ hn' hM).functor W :=
    colimit.w (gluingData hn hQ hn' hM).functor (homOfLE (show W ≤ U₂ from hW₂))
  have e₁ : c₃ ≫ a ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₁ =
      k₁ ≫ colimit.ι (gluingData hn hQ hn' hM).functor W :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₁) hk₁.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (k₁ ≫ ·) hw₁)))
  have e₂ : c₃ ≫ b ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₂ =
      k₂ ≫ colimit.ι (gluingData hn hQ hn' hM).functor W :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ colimit.ι (gluingData hn hQ hn' hM).functor U₂) hk₂.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (k₂ ≫ ·) hw₂)))
  exact e₁.trans ((congrArg (· ≫ colimit.ι (gluingData hn hQ hn' hM).functor W) hk).trans e₂.symm)

end Agreement

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
