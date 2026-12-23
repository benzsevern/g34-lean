module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareCap
public import HodgeLean.Foundations.Program.G34Native.CircleWindingLocalCrossing

@[expose] public section

/-! # The actual winding cap on a parametrized annular square -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A square whose circle map traverses a short normal interval has cap
exactly its reversed right edge, with integer coefficient one.
Source: Hatcher, Algebraic Topology, §§1.3, 3.3, covering displacement and cap. -/
theorem singularSquare_winding_cap {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) (f : C(X, UnitAddCircle))
    (cut r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hH : ∀ a, f (H a) = ((cut - r + 2 * r * (a.1 : ℝ) : ℝ) : UnitAddCircle)) :
    Simplicial.cap ℤ 1 1 (circleWindingCocycle f cut).1 (singularSquareChain H) =
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareRightReverse H)) := by
  let d : C(unitInterval, ℝ) := ⟨fun t ↦ cut - r + 2 * r * (t : ℝ), by fun_prop⟩
  have hd : (circleWindingCocycle f cut).1
      (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareDiagonal H))) = 1 := by
    apply circleWindingCocycle_crossing_positive f cut (singularSquareDiagonal H) d
    · intro t
      exact (hH (t, t)).symm
    all_goals norm_num [d] <;> linarith
  have hl : (circleWindingCocycle f cut).1
      (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareLeft H))) = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, circleWindingCocycle_path f cut (singularSquareLeft H)
      (ContinuousMap.const unitInterval (cut - r)) (by
        intro t
        change ((cut - r : ℝ) : UnitAddCircle) = f (H (0, t))
        rw [hH]
        simp)]
    have he : f (singularSquareLeft H 1) = f (singularSquareLeft H 0) := by
      change f (H (0, 1)) = f (H (0, 0))
      rw [hH, hH]
    rw [he]
    simp
  rw [singularSquare_cap, hd, hl, one_smul, zero_smul, add_zero]

end HodgeLean.Foundations.Program.G34Native
