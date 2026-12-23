module

public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertProper
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Relative étale sheets over a holomorphic base

The input is local to a window of constant relative dimension. Its forward vertical coordinates
are regular evaluations and its inverse sheets are holomorphic into the total analytification.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- The topological pullback of complex points along a map from a parameter space.
Source: SGA 1 (1971), Exposé XII, §1.2 (checked against source). -/
abbrev AnalyticPullback {B : Type} [TopologicalSpace B] {X M : Over (Spec ↧ℂ)}
    (p : X ⟶ M) (q : B → ComplexPoint M) :=
  {x : B × ComplexPoint X // Point.map p x.2 = q x.1}

/-- The analytic-space structure of the product of two complex manifolds.
Source: SGA 1 (1971), Exposé XII, §1.1(b) (checked against source). -/
def manifoldProduct
    (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (B C : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
    [ChartedSpace G C] [IsManifold 𝓘(ℂ, G) ω C] : an_ReducedSpace (B × C) :=
  letI : ChartedSpace (E × G) (B × C) := prodChartedSpace E B G C
  letI : IsManifold 𝓘(ℂ, E × G) ω (B × C) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod B C
  an_manifoldSpace (E × G) (B × C)

/-- The 5a input on a rank-`r` window. Choose a sheet through each pullback point. On a sheet
the base coordinate is unchanged, the forward vertical coordinates are evaluations of regular
sections, and the inverse sheet has holomorphic total-scheme component.
Source: Stacks Project (2026), Lemma 29.37.21 (Tag 054L); SGA 1 (1971), Exposé XII,
§1.2 and §3, Proposition 3.1 (checked against source). -/
structure ChartInput (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (p : X ⟶ M) (q : B → ComplexPoint M) (r : ℕ) where
  sheet : AnalyticPullback p q → OpenPartialHomeomorph (AnalyticPullback p q) (B × (Fin r → ℂ))
  mem_source : ∀ x, x ∈ (sheet x).source
  over_base : ∀ i x, x ∈ (sheet i).source → (sheet i x).1 = x.val.1
  coordinateOpen : AnalyticPullback p q → X.left.Opens
  coordinate : ∀ i, Fin r → Γ(X.left, coordinateOpen i)
  mem_coordinateOpen : ∀ i x, x ∈ (sheet i).source →
    x.val.2 ∈ Point.overOpen (coordinateOpen i)
  coordinate_eq : ∀ i x, x ∈ (sheet i).source → ∀ j,
    (sheet i x).2 j = Point.evaluate (coordinateOpen i) (coordinate i j) x.val.2
  inverse_holomorphic : ∀ i,
    an_IsHom
      (anrem_openSpace (manifoldProduct E (Fin r → ℂ) B (Fin r → ℂ))
        (sheet i).open_target)
      (f4_analytification X) (fun z : (sheet i).target ↦ ((sheet i).symm z).val.2)

#print axioms AnalyticPullback
#print axioms ChartInput

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
