module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualProjectionSubtypeCauchy

@[expose] public section


noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Every reference projection of the specified descended untwist is Cauchy
at every point of the unit polydisc, including all boundary strata.
Source: Schmid, Invent. Math. 22 (1973), §8, summation of exponential
strip estimates and the extension clause of (4.12). -/
theorem boundary_actual_projection_cauchy {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1) (p : ℤ) :
    Cauchy (map (fun y ↦ d1b_proj (boundary_totalUntwist V z₀ y p))
      (𝓝[boundary_punctured n] x)) := by
  refine boundary_cauchy_map_subtype (boundary_punctured n : Set (Fin n → ℂ)) (𝓝 x)
    (fun y ↦ d1b_proj (boundary_totalUntwist V z₀ y p))
    (fun u ↦ d1b_proj (boundary_descendedUntwist V z₀ u p))
    ?_ (boundary_actual_projection_subtype_cauchy hn V z₀ hT x hx p)
  intro u
  rw [boundary_totalUntwist_of_mem]

#print axioms boundary_actual_projection_cauchy
end HodgeLean.Foundations.Program
