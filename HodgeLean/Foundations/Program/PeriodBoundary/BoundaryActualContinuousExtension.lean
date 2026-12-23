module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualProjectionCauchy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionCauchyExtension

@[expose] public section


/-! # Continuous extension of the specified simultaneous untwist -/
noncomputable section
open Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The specified descended simultaneous untwist extends continuously in
its original ambient flag topology to the whole unit polydisc.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27),
(8.34)--(8.35), and the extension clause of (4.12). -/
theorem boundary_actual_continuous_extension {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) :
    ∃ Ψ : (Fin n → ℂ) → d1b_Flag (V.L.fiber (boundary_cover n z₀)),
      ContinuousOn Ψ {u | ∀ j, ‖u j‖ < 1} ∧
      (∀ u : boundary_punctured n, Ψ u = boundary_descendedUntwist V z₀ u) := by
  obtain ⟨Ψ, hΨ, heq⟩ := boundary_flag_extension_of_projection_cauchy
    V.weight (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
    (boundary_punctured_dense_in_polydisc n) (boundary_totalUntwist V z₀)
    (boundary_totalUntwist_continuousOn V z₀ hT)
    (boundary_totalUntwist_mem_compactDual V z₀ hT)
    (fun x hx p ↦ boundary_actual_projection_cauchy hn V z₀ hT x hx p)
  exact ⟨Ψ, hΨ, fun u ↦ (heq u.property).trans (boundary_totalUntwist_of_mem V z₀ u)⟩

#print axioms boundary_actual_continuous_extension
end HodgeLean.Foundations.Program
