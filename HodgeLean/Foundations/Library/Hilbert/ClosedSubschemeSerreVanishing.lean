module

public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs

/-! # Serre vanishing for twists on a closed subscheme of projective space (library unit)

Implication from a finite morphism `ι : W ⟶ ℙⁿ_R` (every closed immersion is one) over a
Noetherian ring `R` and a quasicoherent `O_W`-module `F` of finite type to vanishing of the
positive Čech cohomology of the twists `F ⊗ ι^* 𝒪(d)` on the pulled-back standard cover, for every
`d` from some bound on (`finite_twist_HSucc_subsingleton`); the same in the form of the `hserre`
hypothesis of `projective_flat_highTwist_universalBaseChange` (`finite_twist_serreHypothesis`);
and, for a projective `ι ≫ π` and twists with `R`-flat sections on affine opens, the conclusion of
that theorem with the Serre hypothesis supplied by the vanishing above
(`finite_twist_universalBaseChange`); and global generation: from some twist on,
`F ⊗ ι^* 𝒪(d)` has finitely many generating global sections (`finite_twist_generatingSections`).

The proof reuses the ported Serre vanishing on `ℙⁿ_R`
(`AlgebraicGeometry.ProjSpace.exists_twisting_bound_subsingleton_HSucc`) for `ι_* F`, the
projection isomorphism `ι_* F ⊗ 𝒪(d) ≅ ι_* (F ⊗ ι^* 𝒪(d))` (`pushforwardProjectionMap_isIso`) and
the affine pushforward comparison of Čech complexes (`pushforwardHSuccEquiv`).

Global generation is read off the ported generation on `ℙⁿ_R` (its spanning data,
`ProjSpace.exists_finite_generators_twisting_extensions`) for `ι_* F`, moved along the projection
isomorphism to the charts `ι⁻¹ D₊(xᵢ)` of `W`.

Not claimed: a bound on the twist in terms of `F`; the identification of `F ⊗ ι^* 𝒪(d)` with a
twist family defined from a homogeneous ideal (input (c) of the U9 split).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Serre vanishing on a finite scheme over projective space: for a finite morphism `ι : W ⟶ ℙⁿ_R`
over a Noetherian ring and a coherent `F` on `W`, the positive Čech cohomology of `F ⊗ ι^* 𝒪(d)` on
the pulled-back standard cover vanishes for every `d` from some bound on. Source: Hartshorne,
Algebraic Geometry, GTM 52 (1977), Ch. III, Thm. 5.2(b) (Serre vanishing on a projective scheme over
a Noetherian ring), with Ch. II, Ex. 5.1(d) (projection formula) and Ch. III, Lemma 2.10 (cohomology
of a pushforward from a closed subscheme), citation not checked against the text. -/
theorem finite_twist_HSucc_subsingleton {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ c : ℕ, ∀ d ≥ c, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d))).HSucc
          (ProjSpace.stdCoverPullback ι) q) :=
  ClosedSubschemeSerreVanishingProofs.finite_twist_HSucc_subsingleton_aux ι F

/-- The Serre vanishing in the exact form of the `hserre` hypothesis of
`projective_flat_highTwist_universalBaseChange`, for the twist family `d ↦ F ⊗ ι^* 𝒪(d)`. Source:
Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Thm. 5.2(b), citation not checked against
the text. -/
theorem finite_twist_serreHypothesis {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ D : ℕ, ∀ d ≥ D, ∃ L : W.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d))).HSucc L q) :=
  ClosedSubschemeSerreVanishingProofs.finite_twist_serreHypothesis_aux ι F

/-- Flat high-twist universal base change on a finite scheme over projective space, with the Serre
hypothesis supplied by `finite_twist_serreHypothesis`: if `ι ≫ π` is projective and every twist
`F ⊗ ι^* 𝒪(d)` has `R`-flat sections on affine opens, there is `m₀` such that for `d ≥ m₀` the
degree-zero sections of the twist commute with every scalar extension `R → A` and every fibre has
vanishing positive cohomology. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Thm.
12.11 and Thm. 5.2(b), citation not checked against the text; Nitsure, Construction of Hilbert and
Quot Schemes, arXiv:math/0504590v1 (2005), §4, Thm. 4.3, step (C), citation not checked against the
text. -/
theorem finite_twist_universalBaseChange {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    [IsProjective (ι ≫ ProjSpace.π R n)]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hflat : ∀ d (U : W.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d)) U)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (geometricSectionComparison (ι ≫ ProjSpace.π R n)
          (Limits.pullback.snd (ι ≫ ProjSpace.π R n) (Scheme.TwoAffineOpenCover.specMap R A))
          (Limits.pullback.fst (ι ≫ ProjSpace.π R n) (Scheme.TwoAffineOpenCover.specMap R A))
          Limits.pullback.condition
          (F ⊗ (Scheme.Modules.pullback ι).obj
            ((ProjSpace.twistingSheaf R n).tensorPow d)) ⊤)) ∧
      ∀ (𝔭 : PrimeSpectrum R)
        (K : (Limits.pullback (ι ≫ ProjSpace.π R n)
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
        (q : ℕ), Subsingleton ((toOModulePresheaf
          (Limits.pullback.snd (ι ≫ ProjSpace.π R n)
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst (ι ≫ ProjSpace.π R n)
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
              (F ⊗ (Scheme.Modules.pullback ι).obj
                ((ProjSpace.twistingSheaf R n).tensorPow d)))).HSucc K q) :=
  ClosedSubschemeSerreVanishingProofs.finite_twist_universalBaseChange_aux ι F hflat

/-- Global generation on a finite scheme over projective space: for a finite morphism `ι : W ⟶ ℙⁿ_R`
and a coherent `F` on `W`, from some twist on `F ⊗ ι^* 𝒪(d)` is generated by finitely many global
sections. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Thm. 5.17 (Serre: `F(n)` is
generated by finitely many global sections for `n ≫ 0`, on a projective scheme over a Noetherian
ring; the proof does not use the Noetherian hypothesis for `ℙⁿ_A`) and Ch. II, Ex. 5.1(d), citation
not checked against the text; Grothendieck, EGA III₁, Publ. Math. IHÉS 11 (1961), Thm. 2.2.1,
citation not checked against the text. -/
theorem finite_twist_generatingSections {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ N : ℕ, ∀ d ≥ N,
      ∃ G : (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)).GeneratingSections, G.IsFiniteType :=
  ClosedSubschemeSerreVanishingProofs.finite_twist_generatingSections_aux ι F

/-- Global generation read at a closed immersion, at the produced bound. -/
example {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ N : ℕ, Nonempty (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow N)).GeneratingSections := by
  obtain ⟨N, hN⟩ := finite_twist_generatingSections ι F
  obtain ⟨G, -⟩ := hN N le_rfl
  exact ⟨N, ⟨G⟩⟩

/-- The vanishing read at a closed immersion, in degree one. -/
example {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ c : ℕ, ∀ d ≥ c,
      Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d))).HSucc
          (ProjSpace.stdCoverPullback ι) 0) := by
  obtain ⟨c, hc⟩ := finite_twist_HSucc_subsingleton ι F
  exact ⟨c, fun d hd => hc d hd 0⟩

#print axioms finite_twist_HSucc_subsingleton
#print axioms finite_twist_serreHypothesis
#print axioms finite_twist_universalBaseChange
#print axioms finite_twist_generatingSections

end HodgeLean.Foundations.Library.Hilbert
