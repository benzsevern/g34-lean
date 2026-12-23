module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingPaths
public import HodgeLean.Foundations.Program.G34Native.CircleBranchNormalization

@[expose] public section

/-! # Integer signs for crossings through the specified branch cut -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A lifted path starting just below the cut and ending just above it has
winding cocycle value one, without a monotonicity assumption in between.
Source: Hatcher, Algebraic Topology, §1.3, circle covering displacement. -/
theorem circleWindingCocycle_crossing_positive
    {X : Type} [TopologicalSpace X] (f : C(X, UnitAddCircle)) (cut : ℝ)
    (g : C(unitInterval, X)) (H : C(unitInterval, ℝ))
    (hH : ∀ t, unitCircleProjection (H t) = f (g t))
    (h0 : cut - 1 ≤ H 0) (h0c : H 0 < cut)
    (h1 : cut ≤ H 1) (h1c : H 1 < cut + 1) :
    (circleWindingCocycle f cut).1
      (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex g)) = 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_one, circleWindingCocycle_path f cut g H hH]
  have he0 : f (g 0) = ((H 0 : ℝ) : UnitAddCircle) := (hH 0).symm
  have he1 : f (g 1) = ((H 1 : ℝ) : UnitAddCircle) := (hH 1).symm
  rw [he0, he1, circleBranch_coe_of_below cut (H 0) h0 h0c,
    circleBranch_coe_of_mem cut (H 1) ⟨h1, h1c⟩]
  ring

end HodgeLean.Foundations.Program.G34Native
