module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionInteriorApproximation
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCauchyApproximation
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExtensionRanks

@[expose] public section


/-! # Cauchy reference projections of the actual descended untwist -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Every reference projection of the specified descended untwist is Cauchy
at every point of the unit polydisc, including all boundary strata.
Source: Schmid, Invent. Math. 22 (1973), §8, summation of exponential
strip estimates and the extension clause of (4.12). -/
theorem boundary_actual_projection_subtype_cauchy {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1) (p : ℤ) :
    Cauchy (map (fun u : boundary_punctured n ↦ d1b_proj (boundary_descendedUntwist V z₀ u p))
      (comap Subtype.val (𝓝 x))) := by
  classical
  let S := Finset.univ.filter (fun j : Fin n ↦ x j = 0)
  have hS : ∀ j, j ∈ S ↔ x j = 0 := by simp [S]
  let F : Filter (boundary_punctured n) := comap Subtype.val (𝓝 x)
  have hmap : map (Subtype.val : boundary_punctured n → Fin n → ℂ) F =
      𝓝[boundary_punctured n] x := subtype_coe_map_comap _ _
  have hnWithin : (𝓝[boundary_punctured n] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (boundary_punctured_dense_in_polydisc n hx)
  letI : F.NeBot := (map_neBot_iff (Subtype.val : boundary_punctured n → Fin n → ℂ)).mp
    (hmap.symm ▸ hnWithin)
  obtain ⟨e, he, happrox⟩ := boundary_projection_interior_approximation hn V z₀ hT x hx S hS p
  have hc := boundary_cauchy_map_of_approximations F
    (fun u : boundary_punctured n ↦ d1b_proj (boundary_descendedUntwist V z₀ u p))
    (fun m u ↦ d1b_proj (boundary_totalUntwist V z₀
      (boundary_basePin S ((m : ℝ) + 1) u.val) p)) e he
    (fun m ↦ ⟨_, boundary_pinned_projection_tendsto V z₀ hT x hx S hS
      ((m : ℝ) + 1) (by positivity) p⟩)
    (by simpa only [dist_eq_norm] using happrox)
  exact hc

#print axioms boundary_actual_projection_subtype_cauchy
end HodgeLean.Foundations.Program
