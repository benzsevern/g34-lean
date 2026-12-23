module

public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarizationProofs

@[expose] public section

/-! # The polarization block of the glued family over the theta-type fine moduli

PAPER: weil-qsqrt3-v1.5.tex lem:locus l.357 ("Fix a relatively ample line bundle on the smooth projective family
f : 𝒜 → ℳ") and subsec:moduli l.150 (ℳ with a universal abelian scheme).

`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock`: over FLT's fine moduli `M` of
theta-type polarised abelian schemes over `ℂ` with level `n ≥ 3`, A2u-2P's glued family `gluedFamily` has a
polarization block, i.e. a map of its total space to `ℙᵈ_ℂ` over `ℂ` whose pairing with the structure map is a
closed immersion into `M ×_ℂ ℙᵈ_ℂ`. One named statement: an input on the glued family's own structure, with no
comparison to FLT's framed family over `H`.

Claimed: existence of a block for this one family. Not claimed: any relation between the block's line bundle
`pol^* 𝒪(1)` and the polarizations of the objects, or a block for other families with the same fibres.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Hilbert

namespace AlgebraicGeometry

/-- **The polarization block of the glued family.** For FLT's fine moduli `M` of theta-type polarised abelian
schemes over `ℂ` with level `n ≥ 3`, A2u-2P's glued family `gluedFamily hn hQ hn' hM` has a polarization block over
`Over.mk πM`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.357 and §2.1 subsec:moduli l.150 (checked
against source); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §7.2 and Prop. 6.13 (citation not checked
against the text); EGA II (1961), Cor. 4.6.13 and Prop. 4.5.10 (citation not checked against the text). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock {g N n : ℕ}
    (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.ThetaTypeLocally δ S u →
        PolarisedAbelianScheme.ThetaTypeLocally δ S' u')
    (hn' : IsUnit ((n : ℕ) : ℂ)) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    Nonempty (RelativePolarizationBlock (Over.mk πM)
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)) :=
  PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock_aux hn δ hQ hn' hM

/- The block gives the four polarization fields of `AlgebraicModuliCarrier` at the glued family. -/
example {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.ThetaTypeLocally δ S u →
        PolarisedAbelianScheme.ThetaTypeLocally δ S' u')
    (hn' : IsUnit ((n : ℕ) : ℂ)) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∃ (d : ℕ) (pol : (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.left ⟶
        (degreeProjectiveSpace d).left)
      (hpol : (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom ≫ πM =
        pol ≫ (degreeProjectiveSpace d).hom),
      IsClosedImmersion (pullback.lift
        (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).total.hom pol hpol) := by
  obtain ⟨P⟩ :=
    PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock hn δ hQ hn' hM
  exact ⟨P.dim, P.pol, P.overBase, P.closedImmersion⟩

end AlgebraicGeometry
