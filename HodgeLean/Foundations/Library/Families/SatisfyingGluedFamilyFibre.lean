module

public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamily
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyClassifying
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyLocal
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyUniversal

@[expose] public section

/-! # The canonical fibre identification of the glued family (H-mod unit HM-A2c-2 round 3)

For a `Satisfying` object `X` over a ring `S` with classifying point `x = (pt S s X).1`, the base change of
A2u-2P's glued family `gluedFamily` along `x` is identified with `X.A` over `Spec S` by the classifying morphism
`X.A ⟶ glued` of A2u-2P's step U-glue (`exists_classifyingHom`): its square over `x` is a pullback square
(`isPullback_of_classifyingHom`), and the inverse of the comparison with the fibre product is the identification.

* `IsStructuredFibreIso`: a fibre identification `Φ` respects the group law, the level structure and the
  polarization: over every affine piece of the base along which the point factors through an affine open `U` of
  `M`, `Φ⁻¹` followed by the projection to the glued scheme is an FLT base-change morphism (`IsLocalPullbackHom`:
  a pullback square carrying the group law, the level points and the polarization) into the piece over `U`,
  followed by the piece's inclusion into the glued scheme;
* `gluedFamily_fibreIso`: the canonical fibre identification (a choice of the classifying morphism);
* `gluedFamily_fibreIso_spec`: it respects these structures, and every fibre identification that respects them is
  equal to it (uniqueness from FLT's rigidity of level-`n` structures, `n ≥ 3`).

Claimed here: the definition and the two facts above. Not claimed: a comparison of `Φ` with the group object
`gluedFamily.group` of the glued family, or a polarization on the glued family (statement
`gluedFamily_polarizationBlock`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **The square of a classifying morphism is a pullback square.** A morphism `c : X.A ⟶ glued` over the
classifying point of `X` that restricts, over every affine piece of the base, to the base-change morphism into the
piece over an affine open of `M` (the conclusion of `exists_classifyingHom`) exhibits `X.A` as the fibre product of
the glued scheme with `Spec S` over `M`.
Source: `nonempty_pullback_toBase_iso` (A2u-2P step U, the same argument for a given classifying morphism);
`isPullback_of_forall_openImmersion` (step U-loc); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.exists_isPullback_univ` (checked against source). -/
theorem isPullback_of_classifyingHom {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) (c : X.val.A ⟶ (gluingData hn hQ hn' hM).glued)
    (hcw : c ≫ (gluingData hn hQ hn' hM).toBase = X.val.f ≫ (pt S s X).1)
    (hc : ∀ (R : Type) [CommRing R] (φ : S →+* R) (U : M.affineOpens) (ψ : Γ(M, U.1) →+* R),
      Spec.map (CommRingCat.ofHom φ) ≫ (pt S s X).1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec →
      ∀ (X' : PolarisedAbelianScheme g d n R) (c' : X'.A ⟶ X.val.A)
        (e : X'.A ⟶ (piece hM U).val.A),
        IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X.val X' c' →
        IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val X' e →
        c' ≫ c = e ≫ colimit.ι (gluingData hn hQ hn' hM).functor U) :
    IsPullback c X.val.f (gluingData hn hQ hn' hM).toBase (pt S s X).1 := by
  refine isPullback_of_forall_openImmersion hcw (fun x ↦ ?_)
  obtain ⟨R, _, φ, U, hφ, hx, hU⟩ := exists_openImmersion_specMap (pt S s X).1 x
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec _ U hU
  obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ X.val
  obtain ⟨c', hc'⟩ := isLocalPullbackHom_of_isPullback hu'
  let X' : PolarisedAbelianScheme.Satisfying g d n Q R := ⟨u', hQ S R φ X.val u' hu' X.prop⟩
  have hpt : (pt R (Spec.map (CommRingCat.ofHom φ) ≫ s) X').1 =
      Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec :=
    (hM.pt_pullback S R φ s _ rfl X X' hu').trans hψ
  obtain ⟨e, he⟩ := exists_localPullbackHom_piece hQ hM U ψ X' hpt
  refine ⟨R, inferInstance, φ, hφ, hx, u'.A, u'.f, c', hc'.fst, ?_⟩
  rw [hc R φ U ψ hψ u' c' e hc' he]
  have hsq := he.fst.paste_horiz (isPullback_piece_ι hn hQ hn' hM U)
  rw [← hψ] at hsq
  exact hsq

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

namespace AlgebraicGeometry

/-- **Fibre identifications that respect the group law, the level structure and the polarization.** A fibre
identification `Φ` of the glued family at the classifying point of `X` respects these structures when, for every
affine piece `Spec φ : Spec R ⟶ Spec S` of the base along which the point factors through an affine open `U` of `M`
(by `ψ : Γ(M, U) →+* R`), and every FLT base change `X'` of `X` to `R` with base-change morphism `c'`, the morphism
`c' ≫ Φ⁻¹ ≫ (projection to the glued scheme)` is an FLT base-change morphism `e` of the piece over `U` (a pullback
square over `Spec ψ` carrying the group law, the level points and the polarization: `IsLocalPullbackHom`) followed
by the inclusion of the piece into the glued scheme.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback` and the
hypotheses of `PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source); G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 (the universal family
over the fine moduli space; checked against source). -/
def PolarisedAbelianScheme.Satisfying.IsFineModuli.IsStructuredFibreIso {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S)
    (Φ : (b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)
      (pt S s X).1).total ≅ Over.mk X.val.f) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (U : M.affineOpens) (ψ : Γ(M, U.1) →+* R),
    Spec.map (CommRingCat.ofHom φ) ≫ (pt S s X).1 = Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec →
    ∀ (X' : PolarisedAbelianScheme g d n R), PolarisedAbelianScheme.IsPullback φ X.val X' →
    ∀ c' : X'.A ⟶ X.val.A, IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X.val X' c' →
      ∃ e : X'.A ⟶ (piece hM U).val.A,
        IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ψ)) (piece hM U).val X' e ∧
        c' ≫ Φ.inv.left ≫
            pullback.fst (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
              (pt S s X).1 =
          e ≫ colimit.ι (gluingData hn hQ hn' hM).functor U

/-- **The canonical fibre identification of the glued family.** For a `Satisfying` object `X` over `S`, the base
change of `gluedFamily` along the classifying point of `X` is identified with `X.A` over `Spec S` by the classifying
morphism of A2u-2P's step U-glue: the inverse of the comparison of `X.A` with the fibre product. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 and Thm. thm:transfer l.371 ("the fibre of 𝒜 over the image of
z"; checked against source); `exists_classifyingHom` (A2u-2P step U-glue); Mumford, *Geometric Invariant Theory*,
3rd ed. (1994), §5.1, Def. 5.6 (fine moduli scheme; citation not checked against the text). -/
-- choice-def: the classifying morphism is chosen from A2u-2P's `exists_classifyingHom`; `gluedFamily_fibreIso_spec` characterises the iso (it respects group law, level structure and polarization, and is the only such iso)
def PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    (b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)
      (pt S s X).1).total ≅ Over.mk X.val.f :=
  Over.isoMk
    (isPullback_of_classifyingHom hn hQ hn' hM S s X (exists_classifyingHom hn hQ hn' hM S s X).choose
      (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.1
      (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.2).isoPullback.symm
    (isPullback_of_classifyingHom hn hQ hn' hM S s X (exists_classifyingHom hn hQ hn' hM S s X).choose
      (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.1
      (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.2).isoPullback_inv_snd

/-- **The canonical fibre identification followed by the projection is the classifying morphism.**
Source: `PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso` (definition); Mathlib
`CategoryTheory.IsPullback.isoPullback_hom_fst` (checked against Mathlib source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso_inv_fst {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X).inv.left ≫
        pullback.fst (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
          (pt S s X).1 =
      (exists_classifyingHom hn hQ hn' hM S s X).choose :=
  (isPullback_of_classifyingHom hn hQ hn' hM S s X (exists_classifyingHom hn hQ hn' hM S s X).choose
    (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.1
    (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.2).isoPullback_hom_fst

/-- **Spec of the canonical fibre identification.** (1) `gluedFamily_fibreIso` respects the group law, the level
structure and the polarization (`IsStructuredFibreIso`); (2) every fibre identification of the glued family at the
classifying point of `X` that respects them is equal to it. (2) is FLT's rigidity: two base-change morphisms of
polarised abelian schemes with level-`n` structure along the same map agree when `n ≥ 3` is invertible.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (rigidity) and
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against source); Mumford, *Geometric Invariant Theory*,
3rd ed. (1994), §7.1, Thm. 7.9 (rigidity of level structures; citation not checked against the text); G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 (checked against source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso_spec {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    PolarisedAbelianScheme.Satisfying.IsFineModuli.IsStructuredFibreIso hn hQ hn' hM S s X
        (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X) ∧
      ∀ Φ : (b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)
          (pt S s X).1).total ≅ Over.mk X.val.f,
        PolarisedAbelianScheme.Satisfying.IsFineModuli.IsStructuredFibreIso hn hQ hn' hM S s X Φ →
          Φ = PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X := by
  have h₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli.IsStructuredFibreIso hn hQ hn' hM S s X
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X) := by
    intro R _ φ U ψ hpt X' hX' c' hc'
    let X'' : PolarisedAbelianScheme.Satisfying g d n Q R := ⟨X', hQ S R φ X.val X' hX' X.prop⟩
    have hpt' : (pt R (Spec.map (CommRingCat.ofHom φ) ≫ s) X'').1 =
        Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec :=
      (hM.pt_pullback S R φ s _ rfl X X'' hX').trans hpt
    obtain ⟨e, he⟩ := exists_localPullbackHom_piece hQ hM U ψ X'' hpt'
    refine ⟨e, he, ?_⟩
    rw [PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso_inv_fst]
    exact (exists_classifyingHom hn hQ hn' hM S s X).choose_spec.2 R φ U ψ hpt X' c' e hc' he
  refine ⟨h₀, fun Φ hΦ ↦ ?_⟩
  have hfst : Φ.inv.left ≫
        pullback.fst (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
          (pt S s X).1 =
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X).inv.left ≫
        pullback.fst (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
          (pt S s X).1 := by
    apply hom_ext_of_forall_openImmersion
    intro z
    obtain ⟨R, _, φ, U, hφ, hx, hU⟩ := exists_openImmersion_specMap (pt S s X).1 (X.val.f z)
    obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec _ U hU
    obtain ⟨u', hu'⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ X.val
    obtain ⟨c', hc'⟩ := isLocalPullbackHom_of_isPullback hu'
    obtain ⟨e₁, he₁, h₁⟩ := hΦ R φ U ψ hψ u' hu' c' hc'
    obtain ⟨e₂, he₂, h₂⟩ := h₀ R φ U ψ hψ u' hu' c' hc'
    have hR : IsUnit ((n : ℕ) : R) :=
      isUnit_natCast_of_spec_hom (Spec.map (CommRingCat.ofHom φ) ≫ s) hn'
    have he : e₁ = e₂ := isLocalPullbackHom_unique hn ψ hR he₁ he₂
    obtain ⟨v, hv⟩ := hx
    obtain ⟨b, hb, -⟩ := exists_preimage_of_isPullback hc'.fst z v hv.symm
    refine ⟨u'.A, c', isOpenImmersion_of_isLocalPullbackHom hc' hφ, ⟨b, hb⟩, ?_⟩
    rw [h₁, h₂, he]
  have hsnd : Φ.inv.left ≫
        pullback.snd (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
          (pt S s X).1 =
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X).inv.left ≫
        pullback.snd (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom
          (pt S s X).1 :=
    (Over.w Φ.inv).trans
      (Over.w (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM S s X).inv).symm
  have hinv : Φ.inv = (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn hQ hn' hM
      S s X).inv :=
    Over.OverMorphism.ext (pullback.hom_ext hfst hsnd)
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)

end AlgebraicGeometry

end
