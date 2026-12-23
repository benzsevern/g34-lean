module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyAmpleCocycleProofs

@[expose] public section

/-! # Step E2′ of the polarization block of the glued family: an ample cocycle (HM-A2P-pol)

`exists_affineCover_cocycle_glued_of_locIsoOnBase` (body in
`SatisfyingGluedFamilyAmpleCocycleProofs.lean`): under the hypotheses of step E2, the glued scheme has a finite
affine open cover `V` with sections `w i j` over `V i`, `w i i = 1`, cocycle on overlaps, and non-vanishing locus
`V i ⊓ V j`; this is the input of FLT's quasi-projectivity criterion, which gives step E2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **Step E2′ (an ample cocycle on the glued scheme).** If `M` has an immersion into `ℙᴷ_ℂ` over `ℂ` and an
invertible sheaf `𝓛` on the glued scheme is locally isomorphic over each piece's base to the piece's polarization,
then the glued scheme has a finite affine open cover `V` and sections `w i j ∈ Γ(V i)` with `w i i = 1`, the cocycle
identity on `V i ⊓ V j`, and `D(w i j) = V i ⊓ V j`: twist `𝓛` by a power of `𝒪_M(1)` to an ample sheaf, take
finitely many sections `s i` with affine non-vanishing loci covering the glued scheme, and put `w i j = s j / s i`.
Source: EGA II (1961), Cor. 4.6.13(ii) (a relatively ample sheaf twisted by a power of an ample sheaf of a
quasi-compact base is ample) and Thm. 4.5.2 (an ample sheaf has sections whose non-vanishing loci are affine and cover;
citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType` (the cocycle form of
quasi-projectivity; checked against source). -/
theorem exists_affineCover_cocycle_glued_of_locIsoOnBase {g d n : ℕ} (hn : 3 ≤ n)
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
    ∃ (r : ℕ) (V : Fin r → (gluingData hn hQ hn' hM).glued.Opens) (_ : ∀ i, IsAffineOpen (V i))
      (_ : (⨆ i, V i) = ⊤) (w : ∀ i : Fin r, Fin r → Γ((gluingData hn hQ hn' hM).glued, V i)),
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i k) =
          (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j) *
            (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op
              (w j k)) ∧
      (∀ i j : Fin r, (gluingData hn hQ hn' hM).glued.basicOpen (w i j) = V i ⊓ V j) :=
  exists_affineCover_cocycle_glued_of_locIsoOnBase_aux hn hQ hn' hM ι hι hιπ 𝓛 h𝓛 hloc

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
