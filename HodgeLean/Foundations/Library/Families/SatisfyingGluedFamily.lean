module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGluing
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGroup
public import HodgeLean.Foundations.Library.Families.AbelianSchemeGluing
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs

@[expose] public section

/-! # The glued family of A2u-2P as a definition (H-mod unit HM-A2P-pol)

`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily`: the relative abelian scheme over a fine moduli scheme
`M` of `Satisfying` objects whose total space is the glued scheme of A2u-2P's `gluingData` (the pieces over the
affine opens of `M`, glued along the transitions that FLT rigidity makes unique), with the group law that A2u-1
glues from the pieces' FLT group laws.
* `gluedFamily_total`: its total space is the glued scheme over `M`, by definition;
* `gluedFamily_pointIso`: its base change along the point of each object is that object (A2u-2P's step U), the
  fibre condition of `exists_universalFamily`.

The polarization block of this family is the statement `gluedFamily_polarizationBlock`
(`SatisfyingGluedFamilyPolarization.lean`). Claimed here: the definition and the two facts above; not claimed: any
polarization on the family.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

namespace AlgebraicGeometry

/-- **The glued family of A2u-2P.** Over a fine moduli scheme `M` of `Satisfying` objects (level `n ≥ 3`, with `n`
invertible on the base and `Q` stable under base change), the relative abelian scheme whose total space is the glued
scheme `(gluingData hn hQ hn' hM).toBase` of the pieces, smooth, proper and geometrically integral because each piece
is (A2u-1's `prop_toBase`), with the commutative group law that A2u-1 glues from the pieces' group laws.
Source: Stacks Project, Tag 01LH (relative gluing; checked against Mathlib source,
`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against source); Mumford, *Geometric Invariant Theory*,
3rd ed. (1994), §7.2 (universal family over a fine moduli scheme; citation not checked against the text). -/
-- choice-def: the glued group law is chosen from A2u-1's existence statement `AffineLocalAbelianData.exists_grpObj`; `gluedFamily_total` and `gluedFamily_pointIso` characterise the family
def PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    RelativeAbelianScheme M :=
  haveI : IsZariskiLocalAtTarget @Smooth :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _ inferInstance
  haveI := AbelianSchemeGluingProofs.isClosedUnderIsomorphisms_isIntegral.{0}
  { total := Over.mk (affineLocalAbelianData hn hQ hn' hM).glue.toBase
    smooth := AbelianSchemeGluingProofs.prop_toBase (affineLocalAbelianData hn hQ hn' hM).glue
      (P := @Smooth) (affineLocalAbelianData hn hQ hn' hM).smooth
    proper := AbelianSchemeGluingProofs.prop_toBase (affineLocalAbelianData hn hQ hn' hM).glue
      (P := @IsProper) (affineLocalAbelianData hn hQ hn' hM).proper
    group := (affineLocalAbelianData hn hQ hn' hM).exists_grpObj.choose
    commutative := (affineLocalAbelianData hn hQ hn' hM).exists_grpObj.choose_spec.1
    geometricallyIntegral := (geometricallyIntegral_iff _).2
      (AbelianSchemeGluingProofs.prop_toBase (affineLocalAbelianData hn hQ hn' hM).glue
        (P := geometrically IsIntegral)
        fun U ↦ (geometricallyIntegral_iff _).1
          ((affineLocalAbelianData hn hQ hn' hM).geometricallyIntegral U)) }

/-- **The total space of the glued family is the glued scheme** of A2u-2P's `gluingData`, over `M` by its
structure morphism `toBase`.
Source: `PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily` and
`SatisfyingUniversalFamily.affineLocalAbelianData` (by definition). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_total {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total =
      Over.mk (gluingData hn hQ hn' hM).toBase :=
  rfl

/-- **The fibre condition of the glued family** (A2u-2P's step U): the base change of `gluedFamily` along the point
of a `Satisfying` object `X` over a ring is `X.A` over `Spec S`. This is the first conjunct of the conclusion of
`exists_universalFamily_polarizationBlock` at the witness `gluedFamily`.
Source: `SatisfyingUniversalFamily.nonempty_pullback_toBase_iso` (A2u-2P step U, filled); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` (checked against
source). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_pointIso {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : PolarisedAbelianScheme.Satisfying g d n Q S),
      Nonempty ((b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)
        (pt S s X).1).total ≅ Over.mk X.val.f) :=
  fun S _ s X ↦ nonempty_pullback_toBase_iso hn hQ hn' hM S s X

end AlgebraicGeometry
