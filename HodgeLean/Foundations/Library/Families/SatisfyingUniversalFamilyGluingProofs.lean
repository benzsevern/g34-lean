module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGroup
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyUniversal

@[expose] public section

/-! # Bodies of the two gluing steps of H-mod unit A2u-2P (round 2)

`exists_affineLocalAbelianData_aux` (filled): the relative gluing datum `gluingData` of the pieces
carries the group structures of A2u-1's `AffineLocalAbelianData` (`affineLocalAbelianData`: the
pieces' FLT group laws, moved to the affine opens by `isoSpec`, respected by the transitions).
`nonempty_pullback_toBase_iso_aux` (filled from steps U-loc and U-glue of
`SatisfyingUniversalFamilyUniversal` and the affine-factor case of
`SatisfyingUniversalFamilyLocal`): the glued scheme has the universal property of the fine moduli
scheme (its base change along the classifying point of `X` is `X.A`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Proof of `exists_affineLocalAbelianData_gluingData`. Source: FLT port of
anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.grpObjOverMk` (checked against
source); Stacks Project, Tag 01LH (relative gluing; citation not checked against the text). -/
theorem exists_affineLocalAbelianData_aux {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    ∃ D : AffineLocalAbelianData M, D.glue = gluingData hn hQ hn' hM :=
  ⟨affineLocalAbelianData hn hQ hn' hM, rfl⟩

/-- Proof of `nonempty_pullback_toBase_iso`. Source: FLT port of anthropics/fermats-last-theorem at
6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not checked
against the text). -/
theorem nonempty_pullback_toBase_iso_aux {g d n : ℕ} (hn : 3 ≤ n)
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
    Nonempty ((Over.pullback (pt S s X).1).obj (Over.mk (gluingData hn hQ hn' hM).toBase) ≅
      Over.mk X.val.f) := by
  obtain ⟨c, hcw, hc⟩ := exists_classifyingHom hn hQ hn' hM S s X
  have hP : IsPullback c X.val.f (gluingData hn hQ hn' hM).toBase (pt S s X).1 := by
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
  exact ⟨Over.isoMk hP.isoPullback.symm hP.isoPullback_inv_snd⟩

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
