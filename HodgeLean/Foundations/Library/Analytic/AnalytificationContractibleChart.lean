module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.AnalytificationContractibleChartProofs

@[expose] public section

/-!
# Contractible holomorphic charts on smooth complex schemes

Implication from smoothness of a separated, quasi-compact complex scheme of finite type to a
contractible open neighbourhood of each complex point. The neighbourhood carries a complex
manifold structure, and the identity is holomorphic in both directions between it and the open
subspace of the analytification.

Not claimed: a fixed dimension over the whole scheme, a neighbourhood inside a prescribed open
set, or anything about non-smooth schemes.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Analytic

/-- Each complex point of a smooth complex scheme has a contractible open neighbourhood with a
complex manifold structure that agrees with the analytification on that open set: the
inclusion is holomorphic from the manifold, and the identity is holomorphic to it.
Source: G34 v1.5, proof of `thm:transfer`, TeX 369 (a small polydisc around the point;
checked against source); SGA 1 (1971), Exposé XII, §3, Proposition 3.1 (iv) (`f` smooth iff `f^an`
smooth; checked against source: arXiv math/0206203v2 re-edition, LNM 224 p. 321); the
holomorphic inverse function theorem in a chart. -/
theorem f4_exists_contractibleManifoldChart (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [Smooth X.hom]
    (x : ComplexPoint X) :
    ∃ (U : Opens (ComplexPoint X)) (d : ℕ) (_ : ChartedSpace (Fin d → ℂ) U)
      (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω U) (_ : T2Space U) (_ : SecondCountableTopology U),
      x ∈ U ∧ ContractibleSpace U ∧
        an_IsHom (an_manifoldSpace (Fin d → ℂ) U) (f4_analytification X) (fun b : U ↦ b.val) ∧
        an_IsHom (anrem_openSpace (f4_analytification X) U.isOpen)
          (an_manifoldSpace (Fin d → ℂ) U) id :=
  f4_exists_contractibleManifoldChart_aux X x

example (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [Smooth X.hom] (x : ComplexPoint X) :
    ∃ U : Opens (ComplexPoint X), x ∈ U ∧ ContractibleSpace U := by
  obtain ⟨U, _, _, _, _, _, hx, hc, _, _⟩ := f4_exists_contractibleManifoldChart X x
  exact ⟨U, hx, hc⟩

#print axioms f4_exists_contractibleManifoldChart

end HodgeLean.Foundations.Analytic
