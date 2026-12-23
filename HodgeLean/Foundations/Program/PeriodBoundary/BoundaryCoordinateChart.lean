module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwist
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizedPeriodChart

@[expose] public section

/-! # Fixed reference cell coordinates of the actual periodic untwist -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Fixed reference nilpotent cell coordinates of the normalized actual
single-coordinate untwist. The inverse chart is used with its original
chosen definition; later bounds establish that its argument lies in the cell.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
def boundary_coordinateChart {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (u : ℂ) :
    d1b_nilCoord (V.Q (boundary_cover n z₀)) (d1b_conj (boundary_lifted V z₀ z₀)) :=
  d1b_chartInv (V.Q (boundary_cover n z₀)) (boundary_lifted V z₀ z₀)
    (d1b_conj (boundary_lifted V z₀ z₀)) (d1b_act g (boundary_coordinateUntwist V z₀ z i u))

/-- Fixed reference coordinates retain the actual untwist's unit period.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
theorem boundary_coordinateChart_periodic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (i : Fin n)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    Function.Periodic (boundary_coordinateChart V z₀ z i g) 1 := by
  intro u
  unfold boundary_coordinateChart
  rw [boundary_coordinateUntwist_periodic V z₀ z hT i u]

#print axioms boundary_coordinateChart
#print axioms boundary_coordinateChart_periodic
end HodgeLean.Foundations.Program
