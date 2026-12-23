module

public import HodgeLean.Adapters.HolomorphicPeriodsCocycleProofs

/-! # Proof target for the terminal value of a normalized circle lift -/

public section

open CategoryTheory HodgeLean.Adapters
open scoped Simplicial

namespace HodgeLean.Foundations.Singular

theorem circleSimplexLift_sub_floor_terminal_aux
    (σ : (TopCat.toSSet.obj (TopCat.of UnitAddCircle)) _⦋1⦌) :
    let a := circleSimplexLift σ (Convexity.StdSimplex.single 0)
    let b := circleSimplexLift σ (Convexity.StdSimplex.single 1)
    b - (Int.floor a : ℝ) = (b - (Int.floor b : ℝ)) + (circleWinding σ : ℝ) := by
  dsimp only
  rw [circleWinding_eq σ (circleSimplexLift σ) (circleSimplexLift_spec σ), Int.cast_sub]
  ring

#print axioms circleSimplexLift_sub_floor_terminal_aux

end HodgeLean.Foundations.Singular
