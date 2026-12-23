module

public import HodgeLean.Foundations.Library.Singular.CircleSimplexLiftProofs

/-! # Terminal value of a normalized circle lift

The identity follows from the winding number defined by the difference of endpoint floors.
It applies to every singular edge of `ℝ/ℤ`, including edges with distinct endpoints.
-/

public section

open CategoryTheory HodgeLean.Adapters
open scoped Simplicial

namespace HodgeLean.Foundations.Singular

/-- The lift normalized at vertex `0` ends at the fractional part of the terminal lift
plus the winding number of the edge.
Source: Hatcher, *Algebraic Topology* (2002), §1.1, proof of Theorem 1.7 for the circle
covering convention. The floor identity uses the definition of `circleWinding`. -/
theorem circleSimplexLift_sub_floor_terminal
    (σ : (TopCat.toSSet.obj (TopCat.of UnitAddCircle)) _⦋1⦌) :
    let a := circleSimplexLift σ (Convexity.StdSimplex.single 0)
    let b := circleSimplexLift σ (Convexity.StdSimplex.single 1)
    b - (Int.floor a : ℝ) = (b - (Int.floor b : ℝ)) + (circleWinding σ : ℝ) :=
  circleSimplexLift_sub_floor_terminal_aux σ

#print axioms circleSimplexLift_sub_floor_terminal

end HodgeLean.Foundations.Singular
