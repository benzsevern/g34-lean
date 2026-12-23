module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDescendedUntwistHolomorphic
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHolomorphicProjectionContinuity

@[expose] public section


/-! # Joint continuity of the specified descended untwist -/
noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The actual descended untwist is jointly continuous on the punctured
polydisc in its original reference flag topology, in every base dimension.
Source: Schmid, Invent. Math. 22 (1973), §4, the holomorphic map ψ in (4.12). -/
theorem boundary_descendedUntwist_continuous {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) :
    @Continuous (boundary_punctured n) (d1b_Flag (V.L.fiber (boundary_cover n z₀)))
      inferInstance inferInstance (boundary_descendedUntwist V z₀) := by
  apply continuousOn_univ.mp
  exact
    (boundary_holomorphic_flag_continuous (H := V.L.fiber (boundary_cover n z₀))
      (E := Fin n → ℂ) (U := Set.univ)
      (boundary_descendedUntwist V z₀)
      (fun p ↦ boundary_descendedUntwist_holomorphic V z₀ hT p))

#print axioms boundary_descendedUntwist_continuous
end HodgeLean.Foundations.Program
