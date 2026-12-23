module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLogarithmicGraphProofs

/-! Implication from pairwise-zero logarithms to the local rebasing identity on the positive slit.
The graph-coordinate inverse and the identification of the scalar action column in the limit tangent
chart are not proved in this file. -/

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators
namespace HodgeLean.Foundations.Program

/-- Changing the base point of the inverse logarithmic action gives the
positive generator action on the moving untwisted plane.
Source: G34 v1.5, proof of Proposition 8.5; `boundary_logMotion`,
principal logarithm on the right half-plane and the pairwise-zero product identity. -/
theorem boundary_logarithmic_graph_rebase
    {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (N : Fin n → Module.End ℂ E) (hN : ∀ j k, N j * N k = 0)
    (P : (Fin n → ℂ) → Submodule ℂ E)
    (u : Fin n → ℂ) (j : Fin n) (hu : 0 < (u j).re) :
    let a : ℂ := 2 * Real.pi * Complex.I
    let U := fun t : Fin n → ℂ ↦
      LinearMap.id - ∑ k, (Complex.log (t k) / a) • N k
    (fun s ↦ (P (boundary_logMotion a u j s)).map (U u)) =ᶠ[𝓝 0]
      (fun s ↦ ((P (boundary_logMotion a u j s)).map
        (U (boundary_logMotion a u j s))).map (LinearMap.id + s • N j)) :=
  boundary_logarithmic_graph_rebase_aux N hN P u j hu

example {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (N : Fin n → Module.End ℂ E) (hN : ∀ j k, N j * N k = 0)
    (P : (Fin n → ℂ) → Submodule ℂ E)
    (u : Fin n → ℂ) (j : Fin n) (hu : 0 < (u j).re) :
    let a : ℂ := 2 * Real.pi * Complex.I
    let U := fun t : Fin n → ℂ ↦
      LinearMap.id - ∑ k, (Complex.log (t k) / a) • N k
    (fun s ↦ (P (boundary_logMotion a u j s)).map (U u)) =ᶠ[𝓝 0]
      (fun s ↦ ((P (boundary_logMotion a u j s)).map
        (U (boundary_logMotion a u j s))).map (LinearMap.id + s • N j)) :=
  boundary_logarithmic_graph_rebase N hN P u j hu

end HodgeLean.Foundations.Program
