module

public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparisonProofs

@[expose] public section

/-!
# Sheaf cohomology of the constant sheaf `ℚ` on a manifold is singular cohomology (unit C18)

For a σ-compact Hausdorff space `X` with an atlas modelled on a finite-dimensional real normed
space (every compact topological manifold, and every compact Riemann surface with its complex
atlas), `sheafH_constant_equiv_singular X n` is a `ℚ`-linear equivalence from the sheaf
cohomology `Hⁿ(X; ℚ)` of the constant sheaf (Mathlib's `Sheaf.H`, which F1's ported Stacks layer
uses) to rational singular cohomology. It is the inverse of main's canonical comparison
`RationalSheafComparison.comparison` (`sheafH_constant_equiv_singular_symm_apply`), and it is
natural in every continuous map, homeomorphisms included: F1's pullback
`TopCat.SheafCohomology.constantCohomologyPullback` on the sheaf side matches the singular
pullback `cohomologyMap` (`sheafH_constant_equiv_singular_naturality`). F1's pullback agrees with
main's inverse-image pullback `RationalSheafComparison.sheafPullback`
(`constantCohomologyPullback_eq_sheafPullback`).

The comparison itself (singular cochain sheaves form a flasque resolution of the constant sheaf
on a hereditarily paracompact space with a contractible open basis) is in this library
(`HodgeLean.Foundations.Topology.RationalSheafComparison`); this unit supplies its hypotheses on
manifolds and restates it in the form unit C17 reads.

Scope: general topology and sheaf theory; no G34 term. Not claimed here: any
statement about cup products, compact supports, or non-constant coefficients.
-/

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Topology

namespace HodgeLean.Foundations.Library.SheafSingular

/-- The inverse of `sheafH_constant_equiv_singular` is main's canonical comparison from singular
cohomology to constant-sheaf cohomology, for any contractible-basis witness `hX`. Source: Bredon,
*Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1, citation not checked against the
text; main `RationalSheafComparison.comparison_linearEquiv`. PAPER: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, l.467. -/
theorem sheafH_constant_equiv_singular_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : TopCat.{0}) [ChartedSpace E X]
    [SigmaCompactSpace X] [T2Space X]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (w : Cohomology ℚ X n) :
    (sheafH_constant_equiv_singular (E := E) X n).symm w =
      RationalSheafComparison.comparison X hX n w :=
  sheafH_constant_equiv_singular_symm_apply_aux X hX n w

/-- `sheafH_constant_equiv_singular` sends the canonical image of a singular class back to it.
Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1, citation not
checked against the text; main `RationalSheafComparison.comparison_linearEquiv`. PAPER: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, l.467. -/
theorem sheafH_constant_equiv_singular_apply_comparison {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (w : Cohomology ℚ X n) :
    sheafH_constant_equiv_singular (E := E) X n (RationalSheafComparison.comparison X hX n w) =
      w :=
  sheafH_constant_equiv_singular_apply_comparison_aux X hX n w

/-- Main's isomorphism `f⁻¹ A_Y ≅ A_X` (`RationalSheafComparison.pullbackConstantsIso`) is the
inverse of F1's `TopCat.SheafCohomology.constantSheafIsoPullback`. Source: Mac Lane, *Categories for
the Working Mathematician*, 2nd ed. (GTM 5, 1998), §IV.1, Corollary IV.1.1 (adjoints are unique up
to a unique natural isomorphism), citation not checked against the text; Mathlib
`Adjunction.leftAdjointUniq_inv_app`. PAPER: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma
`lem:gm`, l.467. -/
theorem pullbackConstantsIso_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (A : AddCommGrpCat.{0}) :
    RationalSheafComparison.pullbackConstantsIso f A =
      ((TopCat.SheafCohomology.constantSheafIsoPullback f).app A).symm :=
  pullbackConstantsIso_eq_aux f A

/-- F1's pullback on constant-coefficient sheaf cohomology agrees with main's inverse-image pullback
`RationalSheafComparison.sheafPullback`. Source: Mac Lane, *Categories for the Working
Mathematician*, 2nd ed. (GTM 5, 1998), §IV.1, Corollary IV.1.1 (adjoints are unique up to a unique
natural isomorphism; applied through `pullbackConstantsIso_eq`), citation not checked against the
text; F1 `constantCohomologyPullback_apply`. PAPER: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma
`lem:gm`, l.467. -/
theorem constantCohomologyPullback_eq_sheafPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (v : Sheaf.H (RationalSheafComparison.constants Y) n) :
    TopCat.SheafCohomology.constantCohomologyPullback f (AddCommGrpCat.of ℚ) n v =
      RationalSheafComparison.sheafPullback f n v :=
  constantCohomologyPullback_eq_sheafPullback_aux f n v

/-- Naturality: along any continuous map `f : X ⟶ Y` (a homeomorphism in particular), F1's pullback
on constant-sheaf cohomology corresponds to the singular pullback. Source: Bredon, *Sheaf Theory*,
2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1 (the isomorphism is natural), citation not checked
against the text; main `RationalSheafComparison.comparison_naturality`. PAPER: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, l.467. -/
theorem sheafH_constant_equiv_singular_naturality {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (X Y : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X]
    [T2Space X] [ChartedSpace E' Y] [SigmaCompactSpace Y] [T2Space Y] (f : X ⟶ Y) (n : ℕ)
    (v : Sheaf.H (RationalSheafComparison.constants Y) n) :
    sheafH_constant_equiv_singular (E := E) X n
        (TopCat.SheafCohomology.constantCohomologyPullback f (AddCommGrpCat.of ℚ) n v) =
      cohomologyMap ℚ n f (sheafH_constant_equiv_singular (E := E') Y n v) :=
  sheafH_constant_equiv_singular_naturality_aux X Y f n v

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X] (n : ℕ)
    (w : Cohomology ℚ X n) :
    sheafH_constant_equiv_singular (E := E) X n
      ((sheafH_constant_equiv_singular (E := E) X n).symm w) = w :=
  LinearEquiv.apply_symm_apply _ w

end HodgeLean.Foundations.Library.SheafSingular
