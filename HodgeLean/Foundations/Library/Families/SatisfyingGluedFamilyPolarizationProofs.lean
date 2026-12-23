module

public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamily
public import HodgeLean.Foundations.Library.Families.PolarizationBlock
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarizationSteps
public import HodgeLean.Foundations.Library.Families.PolarizationBlockOfImmersion

@[expose] public section

/-! # Statement: the polarization block of the glued family (H-mod unit HM-A2P-pol)

Statement of `PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock`
(`SatisfyingGluedFamilyPolarization.lean`): the polarization block is
asked of the named family `gluedFamily`, not of an existential family. The existential
`exists_universalFamily_polarizationBlock` follows with witness `gluedFamily`.

Body: steps E1 (`M` is quasi-projective), P (the pieces' polarizations descend to the glued scheme) and E2 (the glued
scheme is then quasi-projective over `ℂ`), `SatisfyingGluedFamilyPolarizationSteps.lean`, give an immersion of the total
space into `ℙᴰ_ℂ` over `ℂ`; `RelativePolarizationBlock.nonempty_of_isImmersion` turns it into a block.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families

namespace AlgebraicGeometry

/-- Proof of `PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock`. Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.357 (checked against source); Mumford, *Geometric Invariant Theory*,
3rd ed. (1994), §7.2 and Prop. 6.13 (citation not checked against the text); EGA II (1961), Cor. 4.6.13 and
Prop. 4.5.10 (citation not checked against the text). -/
theorem PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock_aux {g N n : ℕ}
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
      (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM)) := by
  obtain ⟨K, ι, hι, hιπ⟩ := SatisfyingUniversalFamily.exists_isImmersion_base hn δ hM
  obtain ⟨𝓛, h𝓛, hloc⟩ := SatisfyingUniversalFamily.exists_isInvertible_locIsoOnBase_piece hn hQ hn' hM
  obtain ⟨D, j, hj, hjπ⟩ := SatisfyingUniversalFamily.exists_isImmersion_glued_of_locIsoOnBase hn hQ hn' hM
    ι hι hιπ 𝓛 h𝓛 hloc
  exact RelativePolarizationBlock.nonempty_of_isImmersion (M := Over.mk πM)
    (A := PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM) j hjπ.symm hj

end AlgebraicGeometry
