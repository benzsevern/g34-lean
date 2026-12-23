module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapterProofs

@[expose] public section

/-! # FLT abelian-scheme bundles as relative abelian schemes (H-mod unit A2-0)

Implication from the ported FLT data over a ring `S` (an `AbelianSchemePropertyBundle S f`:
smooth, proper, connected fibres, a relative group law; together with a commutative
`RelativeGroupLaw S f`) to the repository's `RelativeAbelianScheme (Spec S)` whose total space
is `Over.mk f`.

Claimed:
* `AbelianSchemePropertyBundle.geometricallyIntegral_of_ring`: the structure morphism of a
  bundle over a ring is geometrically integral;
* `RelativeGroupLaw.isCommMonObj_grpObjOverMk`: the Yoneda group object of a commutative relative
  group law is commutative;
* `relativeAbelianSchemeOfBundle` (a construction, no choice): the relative abelian scheme with
  total space `Over.mk f` and group object `L.grpObjOverMk`.

Not claimed: anything over a non-affine base (unit A2u-1 glues these pieces), polarizations
(unit A2-1), or a comparison of the group object with one given in another way.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian HodgeLean.Foundations.Program

namespace GoodReductionJacobian

/-- Over a ring, the structure morphism of an FLT abelian-scheme bundle is geometrically integral.
Source: Mathlib `GeometricallyIntegral.iff_geometricallyIntegral_fiber` (fibrewise criterion, checked against
Mathlib source); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`AbelianSchemePropertyBundle.geometricallyIntegral` (field case, statement checked against source). -/
theorem AbelianSchemePropertyBundle.geometricallyIntegral_of_ring {S : Type} [CommRing S]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (hA : AbelianSchemePropertyBundle S f) :
    GeometricallyIntegral f :=
  HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapterProofs.geometricallyIntegral_of_ring_aux hA

example {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f) : GeometricallyIntegral f :=
  hA.geometricallyIntegral_of_ring

/-- A commutative relative group law gives a commutative group object in `Over (Spec S)`.
Source: FLT port at 6e837e75, `RelativeGroupLaw.grpObjOverMk` and `RelativeGroupLaw.IsCommutative` (checked against
source); Mathlib `yonedaGrpObjIsoOfRepresentableBy`. -/
theorem RelativeGroupLaw.isCommMonObj_grpObjOverMk {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) (hc : L.IsCommutative) :
    letI := L.grpObjOverMk; IsCommMonObj (Over.mk f) :=
  HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapterProofs.isCommMonObj_grpObjOverMk_aux L hc

example {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) :
    letI := L.grpObjOverMk; IsCommMonObj (Over.mk f) :=
  L.isCommMonObj_grpObjOverMk hc

end GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families

/-- The relative abelian scheme of an FLT abelian-scheme bundle with a commutative group law.
Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §6 (citation not checked against the text);
FLT port at 6e837e75, `AbelianSchemePropertyBundle` (checked against source). -/
def relativeAbelianSchemeOfBundle {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle S f) : RelativeAbelianScheme (Spec (CommRingCat.of S)) :=
  @RelativeAbelianScheme.mk _ (Over.mk f) hA.smooth hA.proper L.grpObjOverMk
    (RelativeGroupLaw.isCommMonObj_grpObjOverMk L hc) hA.geometricallyIntegral_of_ring

example {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) :
    (relativeAbelianSchemeOfBundle L hc hA).total = Over.mk f := rfl

end HodgeLean.Foundations.Library.Families
