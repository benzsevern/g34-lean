module

public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsProofs

/-! # Relative Lie coordinates and the exponential near the identity
Implications from smooth analytic pullback and from normalized analytic group coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- A smooth abelian scheme pulled back along a holomorphic map carries local relative
coordinates normalized against the chosen fibre exponentials.
Source: Stacks Project (2026), Lemma 29.37.21 (Tag 054L, checked against source),
and Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005),
§7.1 and Remark 7.1.9 (checked against source). -/
theorem relTorus_exists_analyticLieCharts
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ)),
      Nonempty (AnalyticLieCharts E (Fin r → ℂ)
        (fun b : U ↦ (fibreExpHom A (q b) (hP b)).comp (frame b).toLinearMap.toAddMonoidHom)
        (fun b x ↦ pointInPullback A (fun t : U ↦ q t) b x.toMul)
        (fun x ↦ x.1.1)) :=
  relTorus_exists_analyticLieCharts_aux M A q hq hP b₀

example {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ U : Opens B, b₀ ∈ U := by
  obtain ⟨U, hb, _, _, _⟩ := relTorus_exists_analyticLieCharts M A q hq hP b₀
  exact ⟨U, hb⟩

/-- In normalized relative Lie coordinates the fibre exponential is a holomorphic local
chart along the zero section.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1
before Example 7.1.2 (relativization of Lie theory, checked against source);
Corvaja–Noguchi–Zannier, *Analytic and rational sections of relative semi-abelian
varieties*, arXiv:2005.06349v1, §4.2, Eq. (4.6) (checked against source for a disc). -/
theorem analyticLieCharts_hasExponentialChart
    {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    [TopologicalSpace T] {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base) : HasExponentialChart C :=
  analyticLieCharts_hasExponentialChart_aux C

example {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    [TopologicalSpace T] {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base) (b : B) :
    ∃ e : OpenPartialHomeomorph (B × V) T, (b, 0) ∈ e.source := by
  obtain ⟨e, hz, _, _, _⟩ := analyticLieCharts_hasExponentialChart C
  exact ⟨e, hz b⟩

#print axioms relTorus_exists_analyticLieCharts
#print axioms analyticLieCharts_hasExponentialChart

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
