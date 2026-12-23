module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualContinuousExtension

@[expose] public section


/-! # Continuous boundary values of the actual simultaneous untwist -/
noncomputable section
open Topology Manifold
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- Continuous boundary values in the original reference flag space, with
unchanged ranks. This is the asymptotic convergence step, before choosing
local graph coordinates; it asserts no limiting-orbit positivity.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27),
(8.34)--(8.35), and the extension clause of (4.12). -/
theorem schmid_continuous_untwist_aux {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ)
    (Λ : Submodule ℤ (V.L.fiber (boundary_cover n z₀)))
    (hΛ : ∀ j, e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap Λ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    ∃ Ψ : (Fin n → ℂ) → d1b_Flag (V.L.fiber (boundary_cover n z₀)),
      ContinuousOn Ψ {u | ∀ j, ‖u j‖ < 1} ∧
      (∀ u : boundary_punctured n, Ψ u = boundary_descendedUntwist V z₀ u) ∧
      (∀ u, (∀ j, ‖u j‖ < 1) → ∀ p,
        Module.finrank ℂ (Ψ u p) = Module.finrank ℂ (V.F p (boundary_cover n z₀))) := by
  suffices h : ∃ Ψ : (Fin n → ℂ) → d1b_Flag (V.L.fiber (boundary_cover n z₀)),
      ContinuousOn Ψ {u | ∀ j, ‖u j‖ < 1} ∧
      (∀ u : boundary_punctured n, Ψ u = boundary_descendedUntwist V z₀ u) by
    obtain ⟨Ψ, hΨ, heq⟩ := h
    exact ⟨Ψ, hΨ, heq, boundary_continuous_descendedUntwist_finrank V z₀ hT Ψ hΨ heq⟩
  exact boundary_actual_continuous_extension hn V z₀ hT

#print axioms schmid_continuous_untwist_aux
end HodgeLean.Foundations.Program
