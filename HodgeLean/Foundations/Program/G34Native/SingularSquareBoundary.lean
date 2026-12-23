module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareChainFaces

@[expose] public section

/-! # Boundary cancellation for the actual square two-chain -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The common diagonal cancels with its actual singular parametrization.
Source: Hatcher, Algebraic Topology, §2.1, the prism construction. -/
theorem singularSquare_boundary {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) :
    Simplicial.boundary ℤ 1 (singularSquareChain H) =
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareRightReverse H)) -
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareBottom H)) +
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareTop H)) +
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareLeft H)) := by
  simp only [singularSquareChain, map_add, Simplicial.boundary_chainOfSimplex,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hg5_delta_face, singularSquare_first_face,
    singularSquare_second_face]
  norm_num
  abel

end HodgeLean.Foundations.Program.G34Native
