module

public import HodgeLean.Foundations.Program.SchoenSelectedGeometryCurveModels

/-! # Retained projective models of compact analytic curves -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Manifold
open scoped ContDiff
namespace HodgeLean.Foundations
open Program

/-- A projective curve together with its biholomorphic comparison to the given surface.
Source: Forster, Lectures on Riemann Surfaces, GTM 81, §30. -/
structure ProjectiveCurveModel (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] where
  X : Over (Spec ↧ℂ)
  integral : IsIntegral X.left
  smooth : Smooth X.hom
  projective : IsProjective X.hom
  dim : TopologicalSpace.dim X.left = 1
  comparison : C ≃ₜ ComplexPoint X
  holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω comparison
  inverse_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ)
    𝓘(ℂ, ℂ) ω comparison.symm
attribute [instance] ProjectiveCurveModel.integral ProjectiveCurveModel.smooth
  ProjectiveCurveModel.projective

set_option maxHeartbeats 400000 in
/-- Select a model while retaining both analytic comparison directions.
Source: Forster, §30; `s0_curve_model_exists`. -/
def projectiveCurveModel (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] :
    ProjectiveCurveModel C := Classical.choice (by
  obtain ⟨X, hi, hs, hp, hd, e, he, hei⟩ := s0_curve_model_exists C
  exact ⟨⟨X, hi, hs, hp, hd, e, he, hei⟩⟩)

set_option maxHeartbeats 400000 in
/-- A holomorphic map algebraizes between the retained models with its point equation.
Source: Serre, GAGA, Proposition 13; `s0_curve_model_map`. -/
theorem projectiveCurveModel_map {C D : Type}
    [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ω D]
    (M : ProjectiveCurveModel C) (N : ProjectiveCurveModel D)
    (f : C → D) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    ∃ q : M.X ⟶ N.X, ∀ x,
      Point.map q (M.comparison x) = N.comparison (f x) :=
  s0_curve_model_map M.X N.X M.comparison N.comparison
    M.inverse_holomorphic N.holomorphic f hf

#print axioms projectiveCurveModel
#print axioms projectiveCurveModel_map
end HodgeLean.Foundations
