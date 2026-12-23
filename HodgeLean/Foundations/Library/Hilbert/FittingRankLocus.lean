module

public import HodgeLean.Foundations.Library.Hilbert.FittingRankLocusProofs

@[expose] public section

/-!
# The Fitting rank strata of a quasi-coherent module

For a quasi-coherent `𝒪_X`-module `F` of finite type on a scheme `X` and `r : ℕ`,
`fittingRankLocus F r` (in `FittingRankLocusDefs`) is the locally closed subscheme
`Fit_{r-1} F = 0`, `Fit_r F = 𝒪_X`. This module states its universal property:

* `fittingRankLocus_iff_local`: a morphism `g : T ⟶ X` factors through the stratum iff the
  pullback of `F` to `T` is locally free of rank `r`, read on sections over affine opens
  (`IsPullbackLocallyFreeOfRank`);
* `fittingRankLocus_baseChange_iff`: the base change of the stratum along `g : T ⟶ X` is the rank
  `r` locus of the pullback of `F`: a morphism `t : T' ⟶ T` lifts to the fibre product iff the
  pullback of `F` along `t ≫ g` is locally free of rank `r`. It follows from the first statement and
  the universal property of the fibre product.

Scope: the pullback condition is stated on sections, `Γ(T, V) ⊗_{Γ(X, U)} Γ(F, U)` for affine
opens `V ⊆ g⁻¹ U`. Its identification with the sections of Mathlib's
`Scheme.Modules.pullback g` applied to `F` is not stated here. Nothing about flatness or Hilbert
polynomials is claimed.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Fitting

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- **Universal property of the Fitting rank strata**: a morphism `g : T ⟶ X` factors through the
locally closed subscheme `fittingRankLocus F r` iff the pullback of `F` to `T` is locally free of
rank `r`.

Source: The Stacks Project, Chapter "Divisors", Section 31.9 (Fitting ideals: the lemma on the
stratum `Z_r` of a finite type quasi-coherent module, a morphism factors through `Z_r` iff the
pullback is finite locally free of rank `r`), and Chapter "More on Algebra", Section 15.8, Tag 07ZD;
online version of 2026; citation not checked against the text. -/
theorem fittingRankLocus_iff_local {T : Scheme.{u}} (g : T ⟶ X) (r : ℕ) :
    (∃ h : T ⟶ fittingRankLocus F r, h ≫ fittingRankLocusι F r = g) ↔
      IsPullbackLocallyFreeOfRank F g r :=
  fittingRankLocus_iff_local_aux F g r

example {T : Scheme.{u}} (g : T ⟶ X) (r : ℕ) (h : IsPullbackLocallyFreeOfRank F g r) :
    ∃ h : T ⟶ fittingRankLocus F r, h ≫ fittingRankLocusι F r = g :=
  (fittingRankLocus_iff_local F g r).2 h

/-- **Base change of the Fitting rank strata**: along `g : T ⟶ X`, a morphism `t : T' ⟶ T` lifts
to the fibre product `T ×_X fittingRankLocus F r` iff the pullback of `F` along `t ≫ g` is locally
free of rank `r`; that is, the base change of the stratum is the rank `r` locus of the pullback.

Source: The Stacks Project, Chapter "Divisors", Section 31.9 (Fitting ideals: formation of the
strata `Z_r` commutes with base change), online version of 2026; citation not checked against the
text. -/
theorem fittingRankLocus_baseChange_iff {T T' : Scheme.{u}} (g : T ⟶ X) (t : T' ⟶ T) (r : ℕ) :
    (∃ h : T' ⟶ pullback g (fittingRankLocusι F r), h ≫ pullback.fst _ _ = t) ↔
      IsPullbackLocallyFreeOfRank F (t ≫ g) r := by
  rw [← fittingRankLocus_iff_local]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h ≫ pullback.snd _ _, by
      rw [Category.assoc, ← pullback.condition, Category.assoc]⟩
  · rintro ⟨h, hh⟩
    exact ⟨pullback.lift t h hh.symm, pullback.lift_fst _ _ _⟩

example {T T' : Scheme.{u}} (g : T ⟶ X) (t : T' ⟶ T) (r : ℕ)
    (h : IsPullbackLocallyFreeOfRank F (t ≫ g) r) :
    ∃ h : T' ⟶ pullback g (fittingRankLocusι F r), h ≫ pullback.fst _ _ = t :=
  (fittingRankLocus_baseChange_iff F g t r).2 h

end HodgeLean.Foundations.Library.Fitting
