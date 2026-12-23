module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions

@[expose] public section

/-! # The affine-factor case of the universal property (A2u-2P round 2, step U)

Tools for the universal property of the glued scheme `(gluingData hn hQ hn' hM).glued` over the
fine moduli scheme `M`:
* `exists_openImmersion_specMap`: every point of `Spec S` lies in an affine open `Spec R` whose
  image under a morphism `p : Spec S ⟶ M` lies in an affine open `U` of `M`;
* `exists_ringHom_comp_fromSpec`: such a morphism `Spec R ⟶ M` is `Spec ψ ≫ U.fromSpec` for a
  ring map `ψ : Γ(M, U) →+* R`;
* `exists_localPullbackHom_piece`: an object over `R` classified by `Spec ψ ≫ U.fromSpec` is a
  base change of the piece over `U` (fine moduli + FLT base change);
* `isPullback_piece_ι`: the piece over `U` is the pullback of the glued scheme along
  `U.fromSpec`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Every point of a scheme lies in an affine open. Source: Mathlib
`AlgebraicGeometry.Scheme.isBasis_affineOpens` and `TopologicalSpace.Opens.isBasis_iff_nbhd`
(checked against Mathlib source). Source: Hartshorne, *Algebraic Geometry* (1977), §II.2, Exercise
2.4 (citation not checked against the text). -/
theorem exists_affineOpens_mem {M : Scheme.{0}} (y : M) : ∃ U : M.affineOpens, y ∈ U.1 := by
  obtain ⟨U, hU, hyU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp M.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top y)
  exact ⟨⟨U, hU⟩, hyU⟩

/-- A morphism from an affine scheme with image in an affine open `U` factors through
`U.fromSpec` by a ring map out of `Γ(M, U)`.
Source: Mathlib `AlgebraicGeometry.IsOpenImmersion.lift`, `AlgebraicGeometry.Spec.map_preimage`
and `AlgebraicGeometry.IsAffineOpen.isoSpec_inv_ι` (checked against Mathlib source). -/
theorem exists_ringHom_comp_fromSpec {M : Scheme.{0}} {R : Type} [CommRing R]
    (q : Spec (CommRingCat.of R) ⟶ M) (U : M.affineOpens) (hq : Set.range q ⊆ U.1) :
    ∃ ψ : Γ(M, U.1) →+* R, q = Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec := by
  have H : Set.range q ⊆ Set.range U.1.ι := by
    rw [Scheme.Opens.range_ι]
    exact hq
  refine ⟨(Spec.preimage (IsOpenImmersion.lift U.1.ι q H ≫ U.2.isoSpec.hom)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc]
  exact (IsOpenImmersion.lift_fac U.1.ι q H).symm.trans
    (congrArg (IsOpenImmersion.lift U.1.ι q H ≫ ·) (Iso.hom_inv_id_assoc U.2.isoSpec U.1.ι).symm)

/-- Every point of `Spec S` lies in an affine open `Spec R ⟶ Spec S` (an open immersion `Spec φ`)
whose image under `p : Spec S ⟶ M` lies in an affine open of `M`.
Source: Mathlib `AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset` and
`AlgebraicGeometry.Spec.map_preimage` (checked against Mathlib source). -/
theorem exists_openImmersion_specMap {S : Type} [CommRing S] {M : Scheme.{0}}
    (p : Spec (CommRingCat.of S) ⟶ M) (x : Spec (CommRingCat.of S)) :
    ∃ (R : Type) (_ : CommRing R) (φ : S →+* R) (U : M.affineOpens),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
      x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
      Set.range (Spec.map (CommRingCat.ofHom φ) ≫ p) ⊆ U.1 := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (p x)
  obtain ⟨R, f, hf, hxf, hfU⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := p ⁻¹ᵁ U.1) (show x ∈ p ⁻¹ᵁ U.1 from hU)
  have hφ : Spec.map (CommRingCat.ofHom (Spec.preimage f).hom) = f := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨R, inferInstance, (Spec.preimage f).hom, U, ?_, ?_, ?_⟩
  · rw [hφ]
    exact hf
  · rw [hφ]
    exact hxf
  · rw [hφ]
    rintro _ ⟨y, rfl⟩
    exact hfU ⟨y, rfl⟩

section Pieces

variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
  {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
    PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}

/-- **Affine-factor case.** An object over `R` classified by `Spec ψ ≫ U.fromSpec` is a base change
of the piece over `U` along `ψ`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.exists_isPullback_univ` and `PolarisedAbelianScheme.Satisfying.IsFineModuli`
(checked against source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6
(fine moduli scheme; citation not checked against the text). -/
theorem exists_localPullbackHom_piece
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) (U : M.affineOpens)
    {R : Type} [CommRing R] (ψ : Γ(M, U.1) →+* R)
    {r : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of 𝒪)}
    (X : PolarisedAbelianScheme.Satisfying g d n Q R)
    (hX : (pt R r X).1 = Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec) :
    ∃ e : X.val.A ⟶ (piece hM U).val.A,
      IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val X.val e := by
  obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback_univ ψ (piece hM U).val
  have hI : PolarisedAbelianScheme.Iso X.val u' :=
    iso_of_isPullback_of_specMap_comp_pt hQ hM ψ (r := U.2.fromSpec ≫ πM) (s := r) (piece hM U) X
      (by rw [piece_pt, hX]) u' hu'
  obtain ⟨c₁, hc₁⟩ := isLocalPullbackHom_of_isPullback hu'
  obtain ⟨e, he⟩ := isLocalPullbackHom_of_iso hI
  exact ⟨e ≫ c₁, (hc₁.comp he).congr_base (Category.id_comp _)⟩

/-- **The piece over `U` is the pullback of the glued scheme along `U.fromSpec`.**
Source: Mathlib `AlgebraicGeometry.Scheme.Cover.RelativeGluingData.isPullback_natTrans_ι_toBase`
(Stacks Tag 01LH) and `AlgebraicGeometry.IsAffineOpen.isoSpec_inv_ι` (checked against Mathlib
source). -/
theorem isPullback_piece_ι (hn : 3 ≤ n)
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) (U : M.affineOpens) :
    IsPullback (colimit.ι (gluingData hn hQ hn' hM).functor U) (piece hM U).val.f
      (gluingData hn hQ hn' hM).toBase U.2.fromSpec := by
  have h₁ := ((gluingData hn hQ hn' hM).isPullback_natTrans_ι_toBase U).flip
  have hw : U.1.ι ≫ 𝟙 M = U.2.isoSpec.hom ≫ U.2.fromSpec := by
    rw [Category.comp_id]
    exact (Iso.hom_inv_id_assoc U.2.isoSpec U.1.ι).symm
  have h₂ : IsPullback U.1.ι U.2.isoSpec.hom (𝟙 M) U.2.fromSpec := IsPullback.of_vert_isIso ⟨hw⟩
  have h₃ := h₁.paste_vert h₂
  have e₁ : (gluingData hn hQ hn' hM).natTrans.app U ≫ U.2.isoSpec.hom = (piece hM U).val.f := by
    change ((piece hM U).val.f ≫ U.2.isoSpec.inv) ≫ U.2.isoSpec.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e₁, Category.comp_id] at h₃
  exact h₃

end Pieces

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
