module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGluingProofs

@[expose] public section

/-! # The two gluing steps of H-mod unit A2u-2P (round 2)

The universal family over a fine moduli scheme `M` of `Satisfying` objects
(`PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_universalFamily`) is glued from the
relative gluing datum `gluingData` (pieces over the affine opens of `M`, transitions unique by FLT
rigidity; `SatisfyingUniversalFamilyTransitions`). Two steps remain:

* `exists_affineLocalAbelianData_gluingData`: `gluingData` carries A2u-1's group data
  (`AffineLocalAbelianData`), so that A2u-1's `exists_relativeAbelianScheme` applies;
* `nonempty_pullback_toBase_iso`: the base change of the glued scheme along the classifying point
  of a `Satisfying` object `X` over a ring is `X.A`.

Claimed: these two statements. Not claimed: any comparison of group laws on the base change, or a
polarization on the glued family.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **Group data on the gluing datum (A2u-2P step G).** The relative gluing datum of the pieces of a
fine moduli scheme of `Satisfying` objects carries A2u-1's affine-local abelian data: the pieces'
FLT group laws over `Spec Γ(M, U)`, moved to `U` by `isoSpec`, are smooth, proper, geometrically
integral commutative group schemes, and the transitions respect unit and multiplication. Source: FLT
port of anthropics/fermats-last-theorem at 6e837e75, `RelativeGroupLaw.grpObjOverMk` (checked
against source); Stacks Project, Tag 01LH (relative gluing; citation not checked against the text).
Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §6 (citation not checked against the text). -/
theorem exists_affineLocalAbelianData_gluingData {g d n : ℕ} (hn : 3 ≤ n)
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
  exists_affineLocalAbelianData_aux hn hQ hn' hM

/-- **Universal property of the glued scheme (A2u-2P step U).** For a `Satisfying` object `X` over a
ring `S`, the base change of the glued scheme of `gluingData` along the classifying point of `X` is
isomorphic to `X.A` over `Spec S`. Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not checked
against the text). -/
theorem nonempty_pullback_toBase_iso {g d n : ℕ} (hn : 3 ≤ n)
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
      Over.mk X.val.f) :=
  nonempty_pullback_toBase_iso_aux hn hQ hn' hM S s X

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
