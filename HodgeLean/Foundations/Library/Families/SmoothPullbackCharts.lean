module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartsProofs

/-! # Local product charts along a section of a smooth analytic pullback

Implication from a smooth finite-type map and a holomorphic map from a complex manifold.
The fixed-rank window records the geometry needed for a single model across its pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Manifold TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped ContDiff MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackCharts

/-- Analytification of a smooth morphism gives local product charts after holomorphic
pullback, with the native fibre charts and the operations induced by relative morphisms.
The charts along the chosen section are centred at zero.
Source: SGA 1 (1971), Exposé XII, Proposition 3.1 (citation not checked against the text);
Serre, Géométrie algébrique et géométrie analytique (1956), §2 (citation not checked against the text);
Stacks Project (2026), Lemma 29.37.21, Tag 054L (checked against sourceification). -/
theorem smoothPullback_sectionCharts
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (X : Over M.left) [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (s : (𝟙_ (Over M.left)) ⟶ X) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (b₀ : B) (W : M.left.Opens) (r : ℕ)
    (hb₀ : q b₀ ∈ Point.overOpen W)
    (hr : SmoothOfRelativeDimension r (pullback.snd X.hom W.ι)) :
    ∃ (U : Opens B) (_ : b₀ ∈ U),
      Nonempty (SectionCharts E X (fun b : U ↦ q b) s r) :=
  smoothPullback_sectionCharts_aux M X s q hq b₀ W r hb₀ hr

example {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (X : Over M.left) [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (s : (𝟙_ (Over M.left)) ⟶ X) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (b₀ : B) (W : M.left.Opens) (r : ℕ)
    (hb₀ : q b₀ ∈ Point.overOpen W)
    (hr : SmoothOfRelativeDimension r (pullback.snd X.hom W.ι)) :
    ∃ (U : Opens B) (hb : b₀ ∈ U)
      (C : SectionCharts E X (fun b : U ↦ q b) s r),
      ((⟨b₀, hb⟩ : U), 0) ∈ C.chart.source := by
  obtain ⟨U, hb, ⟨C⟩⟩ := smoothPullback_sectionCharts M X s q hq b₀ W r hb₀ hr
  exact ⟨U, hb, C, C.zero_mem ⟨b₀, hb⟩⟩

#print axioms smoothPullback_sectionCharts

end HodgeLean.Foundations.Library.Families.SmoothPullbackCharts
