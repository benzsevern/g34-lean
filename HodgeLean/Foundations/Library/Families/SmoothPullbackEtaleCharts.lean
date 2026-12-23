module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleChartsProofs

/-! # A relative étale chart and its analytic sheet

Implication from a smooth constant-rank neighbourhood and a holomorphic base map.
The output covers the actual pullback on a shrink of the base and records the algebraic
étale factorizations giving the analytic vertical coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- Produce the relative étale charts and analytic sheets over a holomorphic base map.
Source: Stacks Project (2026), Lemma 29.37.21 (Tag 054L); SGA 1 (1971), Exposé XII,
§1.2 and §3, Proposition 3.1 (checked against source). -/
theorem smoothPullback_etaleCharts
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (p : X ⟶ M) (q : B → ComplexPoint M) (b₀ : B) (W : M.left.Opens) (r : ℕ) :
    HasEtaleChartsAfterPullback (E := E) p q b₀ W r :=
  smoothPullback_etaleCharts_aux p q b₀ W r

example
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (p : X ⟶ M) (q : B → ComplexPoint M) (b₀ : B) (W : M.left.Opens)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q) (hb : q b₀ ∈ Point.overOpen W)
    (hr : SmoothOfRelativeDimension 0 (pullback.snd p.left W.ι)) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (C : ChartInput E p (fun b : U ↦ q b) 0),
      ∀ x, (C.sheet x x).1 = x.val.1 := by
  obtain ⟨U, hU, _, C, _⟩ := smoothPullback_etaleCharts (E := E) p q b₀ W 0 hq hb hr
  exact ⟨U, hU, C, fun x ↦ C.over_base x x (C.mem_source x)⟩

#print axioms smoothPullback_etaleCharts

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
