module

public import HodgeLean.Foundations.Program.G34Native.SingularDualChain

@[expose] public section

/-! # Explicit ordered singular triangles of the unit square -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The square triangle with ordered vertices `(0,0)`, `(1,1)`, `(1,0)`.
Source: Hatcher, Algebraic Topology, §2.1, the triangular prism construction. -/
def singularSquareFirstCoordinates : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
  ⟨fun s ↦ (⟨s.weights 1 + s.weights 2, by
      have ht : s.weights 0 + s.weights 1 + s.weights 2 = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using s.total_of_fintype
      exact ⟨add_nonneg (s.weights_nonneg 1) (s.weights_nonneg 2),
        by linarith [s.weights_nonneg 0]⟩⟩,
    ⟨s.weights 1, by
      have ht : s.weights 0 + s.weights 1 + s.weights 2 = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using s.total_of_fintype
      exact ⟨s.weights_nonneg 1, by linarith [s.weights_nonneg 0, s.weights_nonneg 2]⟩⟩),
    by fun_prop⟩

/-- The square triangle with ordered vertices `(0,0)`, `(0,1)`, `(1,1)`.
Source: Hatcher, Algebraic Topology, §2.1, the triangular prism construction. -/
def singularSquareSecondCoordinates : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
  ⟨fun s ↦ (⟨s.weights 2, by
      have ht : s.weights 0 + s.weights 1 + s.weights 2 = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using s.total_of_fintype
      exact ⟨s.weights_nonneg 2, by linarith [s.weights_nonneg 0, s.weights_nonneg 1]⟩⟩,
    ⟨s.weights 1 + s.weights 2, by
      have ht : s.weights 0 + s.weights 1 + s.weights 2 = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using s.total_of_fintype
      exact ⟨add_nonneg (s.weights_nonneg 1) (s.weights_nonneg 2),
        by linarith [s.weights_nonneg 0]⟩⟩), by fun_prop⟩

end HodgeLean.Foundations.Program.G34Native
