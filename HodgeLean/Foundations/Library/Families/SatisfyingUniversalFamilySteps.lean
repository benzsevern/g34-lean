module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType

@[expose] public section

/-! # Gluing steps for the universal family over a fine moduli scheme of `Satisfying` objects

One-step consequences of FLT's `PolarisedAbelianScheme.Satisfying.IsFineModuli` used by the gluing
proof of `PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_universalFamily` (H-mod unit
A2u-2P). The inputs are:

* `isUnit_natCast_of_spec_hom`: a natural number invertible on the base stays invertible over every
  ring above it (the rigidity theorem of FLT needs `n` invertible on each affine piece);
* `exists_affinePiece`: over each affine open `U` of the moduli scheme, an object over `Γ(M, U)`
  classified by `Spec Γ(M, U) ⟶ M`;
* `iso_of_isPullback_of_specMap_comp_pt` and `iso_restriction_of_isPullback`: when the predicate is
  stable under base change, any base change of one object is isomorphic to the object classified by
  the composite point; in particular a restriction of the piece over `U` is isomorphic to the piece
  over `V ≤ U`.

The existence of a base change (FLT `PolarisedAbelianScheme.exists_isPullback_univ`) and the
uniqueness of isomorphisms (FLT `PolarisedAbelianScheme.iso_hom_eq_id_of_three_le`) are not.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- A natural number invertible in the base ring `𝒪` stays invertible in every ring `S` with a morphism
`Spec S ⟶ Spec 𝒪`: the morphism is `Spec` of a ring map `𝒪 →+* S`. Source: Hartshorne, *Algebraic
Geometry* (1977), Prop. II.2.3(c) (morphisms of affine schemes are ring maps; citation not checked
against the text); Mathlib `AlgebraicGeometry.Spec.preimage` (checked against Mathlib source). -/
theorem isUnit_natCast_of_spec_hom {𝒪 S : Type} [CommRing 𝒪] [CommRing S] {n : ℕ}
    (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (hn : IsUnit ((n : ℕ) : 𝒪)) :
    IsUnit ((n : ℕ) : S) := by
  have h := hn.map (Spec.preimage s).hom
  rwa [map_natCast] at h

/-- **The affine pieces.** Over every affine open `U` of a fine moduli scheme `M` of `Satisfying`
objects there is an object over `Γ(M, U)` whose classifying point is `Spec Γ(M, U) ⟶ M`. Source: FLT
port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli.pt_surjective` (checked against source); Mumford,
*Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (fine moduli scheme; citation not
checked against the text). -/
theorem exists_affinePiece {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) (U : M.affineOpens) :
    ∃ X : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, U.1),
      (pt Γ(M, U.1) (U.2.fromSpec ≫ πM) X).1 = U.2.fromSpec := by
  obtain ⟨X, hX⟩ := hM.pt_surjective Γ(M, U.1) (U.2.fromSpec ≫ πM) ⟨U.2.fromSpec, rfl⟩
  exact ⟨X, congrArg Subtype.val hX⟩

/-- **Base change of one object compared with another (fine-moduli step).** Let `X` over `R` and `Y`
over `S` be `Satisfying` objects whose classifying points satisfy `Spec ψ ≫ pt X = pt Y` for a ring map
`ψ : R →+* S`. If the predicate `Q` is stable under base change, every base change `u'` of `X.val` along
`ψ` is isomorphic to `Y.val`. Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (fields `pt_pullback`, `pt_injective`; checked against
source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not checked
against the text). -/
theorem iso_of_isPullback_of_specMap_comp_pt {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S)
    {r : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of 𝒪)}
    {s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)}
    (X : PolarisedAbelianScheme.Satisfying g d n Q R) (Y : PolarisedAbelianScheme.Satisfying g d n Q S)
    (hpt : Spec.map (CommRingCat.ofHom ψ) ≫ (pt R r X).1 = (pt S s Y).1)
    (u' : PolarisedAbelianScheme g d n S) (hu' : PolarisedAbelianScheme.IsPullback ψ X.val u') :
    PolarisedAbelianScheme.Iso Y.val u' := by
  have hs : Spec.map (CommRingCat.ofHom ψ) ≫ r = s :=
    calc Spec.map (CommRingCat.ofHom ψ) ≫ r
        = Spec.map (CommRingCat.ofHom ψ) ≫ ((pt R r X).1 ≫ πM) := by rw [(pt R r X).2]
      _ = (pt S s Y).1 ≫ πM := by rw [← Category.assoc, hpt]
      _ = s := (pt S s Y).2
  let Y' : PolarisedAbelianScheme.Satisfying g d n Q S := ⟨u', hQ R S ψ X.val u' hu' X.prop⟩
  have h1 : (pt S s Y').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt R r X).1 :=
    hM.pt_pullback R S ψ r s hs X Y' hu'
  exact hM.pt_injective S s Y Y' (Subtype.ext (hpt.symm.trans h1.symm))

/-- **Transitions between affine pieces.** For affine opens `V ≤ U` of `M` with pieces `X_U`, `X_V`
classified by `Spec Γ(M, U) ⟶ M` and `Spec Γ(M, V) ⟶ M`, every base change of `X_U` along the
restriction `Γ(M, U) ⟶ Γ(M, V)` is isomorphic to `X_V` (given base-change stability of `Q`).
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against source); Mathlib
`AlgebraicGeometry.IsAffineOpen.map_fromSpec` (checked against Mathlib source); Stacks Project,
Tag 01LH (relative gluing; citation not checked against the text). -/
theorem iso_restriction_of_isPullback {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {U V : M.affineOpens} (h : V.1 ≤ U.1)
    (XU : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, U.1))
    (hXU : (pt Γ(M, U.1) (U.2.fromSpec ≫ πM) XU).1 = U.2.fromSpec)
    (XV : PolarisedAbelianScheme.Satisfying g d n Q Γ(M, V.1))
    (hXV : (pt Γ(M, V.1) (V.2.fromSpec ≫ πM) XV).1 = V.2.fromSpec)
    (u' : PolarisedAbelianScheme g d n Γ(M, V.1))
    (hu' : PolarisedAbelianScheme.IsPullback (M.presheaf.map (homOfLE h).op).hom XU.val u') :
    PolarisedAbelianScheme.Iso XV.val u' :=
  iso_of_isPullback_of_specMap_comp_pt hQ hM (M.presheaf.map (homOfLE h).op).hom
    (r := U.2.fromSpec ≫ πM) (s := V.2.fromSpec ≫ πM) XU XV
    (by rw [hXU, hXV]; exact U.2.map_fromSpec V.2 (homOfLE h).op) u' hu'

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
