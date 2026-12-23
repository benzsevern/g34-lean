module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati

@[expose] public section

/-! # Base-change morphisms of polarised abelian schemes with polarizations matched locally

The predicate used to glue the pieces of a fine moduli scheme of `Satisfying` objects (H-mod unit
A2u-2P round 2): `c : u'.A ⟶ u.A` is a pullback square over a morphism of affine bases carrying the
group law and the level structure, with the polarizations isomorphic locally on the base (FLT's
`Polarisation.LocIsoOnBase`). These are the hypotheses of FLT's rigidity theorem
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- `c : u'.A ⟶ u.A` exhibits `u'` as a base change of `u` along `σ : Spec S' ⟶ Spec S`: a pullback
square over `σ` carrying the group law and the level structure, with the pulled-back polarization
isomorphic to that of `u'` locally on `Spec S'`. Source: FLT port of anthropics/fermats-last-theorem
at 6e837e75, `PolarisedAbelianScheme.IsPullback` and the hypotheses of
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (checked against
source). Source: Mumford et al., *Geometric Invariant Theory*, 3rd ed. (1994), Ch. 6, §1 (citation
not checked against the text). -/
def IsLocalPullbackHom {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    (σ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S') (c : u'.A ⟶ u.A) :
    Prop :=
  ∃ hc : CategoryTheory.IsPullback c u'.f u.f σ,
    (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ c =
        (u.L.mul (t' ≫ σ)
          ⟨x.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ c, by rw [Category.assoc, hc.w, ← Category.assoc, y.2]⟩).1) ∧
    (∀ i, (u'.P i).1 ≫ c = σ ≫ (u.P i).1) ∧
    Polarisation.LocIsoOnBase u'.f ((Scheme.Modules.pullback c).obj u.pol) u'.pol

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

end
