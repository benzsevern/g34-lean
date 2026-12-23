module

public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarizationStepsProofs

@[expose] public section

/-! # Three steps of the polarization block of A2u-2P's glued family

The body of `gluedFamily_polarizationBlock_aux` is built from three named steps and the Library lemma
`RelativePolarizationBlock.nonempty_of_isImmersion` (`PolarizationBlockOfImmersion.lean`):
* `exists_isInvertible_locIsoOnBase_piece` (step P): the pieces' polarizations descend to an invertible sheaf on the
  glued scheme, up to local isomorphism over each piece's base;
* `exists_isImmersion_base` (step E1): the theta-type fine moduli scheme `M` over `ℂ` is quasi-projective;
* `exists_isImmersion_glued_of_locIsoOnBase` (step E2): with such a sheaf and such an `M`, the glued scheme is
  quasi-projective over `ℂ`.
Claimed: these three statements. Not claimed: anything about the block's line bundle beyond its existence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **Step P (the polarization descends to the glued family).** The glued scheme of A2u-2P's pieces carries an
invertible sheaf whose pullback to each piece is locally isomorphic over the piece's base to the piece's
polarization: rigidified along the unit section, the pieces' polarizations have unique isomorphisms on overlaps (the
transitions carry them to each other locally over the base, last clause of `IsLocalPullbackHom`), so they glue.
Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §0.5(d) and Prop. 6.1 (rigidified line bundles on an
abelian scheme; citation not checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §5, Cor. 6
(seesaw; citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme` field `pol` and `SatisfyingUniversalFamily.IsLocalPullbackHom` (last clause; checked
against source). -/
theorem exists_isInvertible_locIsoOnBase_piece {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    ∃ 𝓛 : (gluingData hn hQ hn' hM).glued.Modules, Scheme.Modules.IsInvertible 𝓛 ∧
      ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f
        ((Scheme.Modules.pullback (colimit.ι (gluingData hn hQ hn' hM).functor U)).obj 𝓛)
        (piece hM U).val.pol :=
  exists_isInvertible_locIsoOnBase_piece_aux hn hQ hn' hM

/-- **Step E1 (the theta-type fine moduli scheme is quasi-projective).** A fine moduli scheme `M` of theta-type
objects over `ℂ` with level `n ≥ 3` has an immersion into some `ℙᴷ_ℂ` over `ℂ`: the theta type forces
`∏ δ = N + 1` (the object over the zero ring carries a frame `Fin (N + 1) ≃ ∏ ZMod (δ i)`), FLT's A1 theorem then
gives a quasi-projective fine moduli scheme, and fine moduli schemes are unique up to isomorphism over the base.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, P3 layer 52
`Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective` (checked against source); Mumford, *Geometric
Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (uniqueness of a fine moduli scheme; citation not checked
against the text). -/
theorem exists_isImmersion_base {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∃ (K : ℕ) (ι : M ⟶ (degreeProjectiveSpace K).left),
      IsImmersion ι ∧ ι ≫ (degreeProjectiveSpace K).hom = πM :=
  exists_isImmersion_base_aux hn δ hM

/-- **Step E2 (a relatively ample sheaf over a quasi-projective base).** If `M` has an immersion into `ℙᴷ_ℂ` over `ℂ`
and an invertible sheaf on the glued scheme is locally isomorphic over each piece's base to the piece's polarization
(which embeds the piece by sections, `pol_veryAmple`), then the glued scheme has an immersion into some `ℙᴰ_ℂ` over
`ℂ`: the sheaf is ample relative to `M`, a twist by a power of `𝒪_M(1)` is ample on the glued scheme, and a scheme of
finite type over `ℂ` with an ample sheaf is quasi-projective. Source: EGA II (1961), Cor. 4.6.13(ii) (a relatively
ample sheaf twisted by a power of an ample sheaf of a quasi-compact base is ample) and Prop. 4.5.10 (finite type over a
field with an ample sheaf is quasi-projective); Hartshorne, *Algebraic Geometry* (1977), Thm. II.7.6 and Ex. II.7.14
(none of these citations checked against the text). -/
theorem exists_isImmersion_glued_of_locIsoOnBase {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : ℂ)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {K : ℕ} (ι : M ⟶ (degreeProjectiveSpace K).left) (hι : IsImmersion ι)
    (hιπ : ι ≫ (degreeProjectiveSpace K).hom = πM)
    (𝓛 : (gluingData hn hQ hn' hM).glued.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hloc : ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f
      ((Scheme.Modules.pullback (colimit.ι (gluingData hn hQ hn' hM).functor U)).obj 𝓛)
      (piece hM U).val.pol) :
    ∃ (D : ℕ) (j : (gluingData hn hQ hn' hM).glued ⟶ (degreeProjectiveSpace D).left),
      IsImmersion j ∧ j ≫ (degreeProjectiveSpace D).hom = (gluingData hn hQ hn' hM).toBase ≫ πM :=
  exists_isImmersion_glued_of_locIsoOnBase_aux hn hQ hn' hM ι hι hιπ 𝓛 h𝓛 hloc

/- The projective space of steps E1 and E2 is FLT's `ProjSpace.π ℂ K`, the space of A1's quasi-projectivity clause. -/
example (K : ℕ) : (degreeProjectiveSpace K).hom = ProjSpace.π ℂ K :=
  rfl

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
