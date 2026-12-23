module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryChartFrameTransport
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Graph charts from transverse frames

A frame whose upper block is invertible represents a graph. The normalized
coordinates are the lower block multiplied by the inverse upper block.
These identities are the finite-dimensional chart step in chart control.
-/

noncomputable section
open Topology

namespace HodgeLean.Foundations.Program

/-- Changing the column basis by an invertible matrix preserves its span.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
affine Grassmannian charts. -/
theorem boundary_columns_span_mul {m : Type*} [Fintype m] {r : ℕ}
    (M : Matrix m (Fin r) ℂ) (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : IsUnit A.det) :
    Submodule.span ℂ (Set.range (M * A).col) =
      Submodule.span ℂ (Set.range M.col) := by
  have hs : Function.Surjective A.mulVecLin := by
    intro x
    refine ⟨A⁻¹.mulVec x, ?_⟩
    change A.mulVec (A⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]

#print axioms boundary_columns_span_mul

/-- A transverse block frame has the graph coordinates `B * A⁻¹`.
Normalization changes the basis of the subspace, rather than the subspace.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
affine Grassmannian charts. -/
theorem boundary_graph_chart_span {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin s) (Fin r) ℂ)
    (hA : IsUnit A.det) :
    Submodule.span ℂ (Set.range (boundary_graphFrame (B * A⁻¹))) =
      Submodule.span ℂ (Set.range (Matrix.fromRows A B).col) := by
  have heq : (Matrix.fromRows A B * A⁻¹).col = boundary_graphFrame (B * A⁻¹) := by
    funext i x
    rw [Matrix.fromRows_mul, Matrix.mul_nonsing_inv A hA]
    rcases x with j | k
    · change (1 : Matrix (Fin r) (Fin r) ℂ) j i = (Pi.single i (1 : ℂ) : Fin r → ℂ) j
      simp only [Matrix.one_apply, Pi.single_apply, eq_comm]
    · rfl
  rw [← heq]
  exact boundary_columns_span_mul (Matrix.fromRows A B) A⁻¹
    (Matrix.isUnit_nonsing_inv_det A hA)

#print axioms boundary_graph_chart_span

end HodgeLean.Foundations.Program
