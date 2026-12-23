module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

/-! Analytic regularity from complex differentiability in finite-dimensional charts. -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Motives

/-- Complex manifold differentiability implies the specified analytic
regularity on a finite-dimensional complex manifold with Banach target. -/
theorem complex_mdifferentiable_contMDiff_analytic
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (f : M → F) (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f := by
  apply contMDiff_iff.mpr
  refine ⟨hf.continuous, ?_⟩
  intro x y
  have hd := (mdifferentiable_iff.mp hf).2 x y
  simp only [mfld_simps] at hd ⊢
  exact (AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn
    (chartAt E x).open_target hd).contDiffOn (chartAt E x).open_target.uniqueDiffOn

end HodgeLean.Foundations.Motives
