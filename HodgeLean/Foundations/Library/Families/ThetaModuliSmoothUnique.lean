module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothUniqueProofs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback

/-! # G34 HMOD.4, S1-F: two fine moduli schemes over `ℂ` of one stable functor are isomorphic

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 ("`ℳ = Γ(ℓ)\ℋ` is a smooth connected quasi-projective variety"); the
paper is silent on uniqueness of fine moduli, which is bookkeeping: the smoothness route
`thetaTypeFineModuli_smooth_of_targets` compares a given theta-type fine moduli `M` with FLT's quasi-projective one.

- `satisfying_isFineModuli_unique` (S1-F): two fine moduli schemes over `ℂ` of `Satisfying g d n Q`, for `Q` stable
  under `PolarisedAbelianScheme.IsPullback`, are isomorphic over `ℂ`.

Claimed: the implication from the two fine moduli properties to an isomorphism over `ℂ`. Not claimed: uniqueness of
the isomorphism, or anything for a `Q` not stable under pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **S1-F (uniqueness of fine moduli over `ℂ`).** Bookkeeping: paper silent (G34 v1.5 §2.2 subsec:moduli l.150 uses
one moduli space `ℳ`). Two fine moduli schemes over `ℂ` of the same functor `Satisfying g d n Q`, with `Q` stable
under `PolarisedAbelianScheme.IsPullback`, are isomorphic over `ℂ`. Source: Eisenbud–Harris, *The Geometry of
Schemes*, GTM 197 (2000), §VI.1 (a scheme is determined by its functor of points on affine schemes; citation not
checked against the text); Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (citation not
checked against the text); FLT port at 6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli`. -/
theorem satisfying_isFineModuli_unique : satisfying_isFineModuli_unique_target :=
  satisfying_isFineModuli_unique_aux

/- Two theta-type fine moduli over `ℂ` are isomorphic over `ℂ`. -/
example {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {M M₀ : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)} {πM₀ : M₀ ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    {pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM₀}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (hM₀ : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M₀ πM₀ pt₀) :
    ∃ e : M ≅ M₀, e.hom ≫ πM₀ = πM :=
  satisfying_isFineModuli_unique
    (fun _ _ _ _ φ u u' h hu ↦ PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu) hM hM₀

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
