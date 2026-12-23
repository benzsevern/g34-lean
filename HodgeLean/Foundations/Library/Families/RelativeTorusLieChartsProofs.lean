module

public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs
public import HodgeLean.Foundations.Library.Families.RelativeExponentialLocalChart
public import HodgeLean.Foundations.Library.Families.RelativeTorusLieAtlasAssembly
public import HodgeLean.Foundations.Library.Families.RelativeDimensionLocus
public import HodgeLean.Foundations.Library.Families.SmoothPullbackCharts

/-! # Analytic pullback charts and the local exponential germ
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

theorem relTorus_exists_analyticLieCharts_aux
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
        (fun x ↦ x.1.1)) := by
  obtain ⟨W, r, hW, hr⟩ := RelativeDimensionLocus.relTorus_exists_open_relDim M A (q b₀)
  let _ : IsProper A.total.hom := A.proper
  obtain ⟨U, hb, ⟨D⟩⟩ := SmoothPullbackCharts.smoothPullback_sectionCharts
    M A.total η[A.total] q hq b₀ W r hW (hr W le_rfl)
  obtain ⟨frame, hframe⟩ := normalizedLieCharts_of_sectionCharts A
    (fun b : U ↦ q b) (fun b ↦ hP b) D
  exact ⟨U, hb, r, frame, hframe⟩

theorem analyticLieCharts_hasExponentialChart_aux
    {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    [TopologicalSpace T] {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base) : HasExponentialChart C := by
  exact hasExponentialChart_of_normalization C

#print axioms relTorus_exists_analyticLieCharts_aux
#print axioms analyticLieCharts_hasExponentialChart_aux

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
