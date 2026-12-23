module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareFaceCoordinates

@[expose] public section

/-! # A concrete two-triangle singular chain for a parametrized square -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

variable {X : Type} [TopologicalSpace X]

/-- The two ordered triangles of a square, with downward periodic direction
corresponding to positive complex surface orientation.
Source: Hatcher, Algebraic Topology, §2.1, the prism construction. -/
def singularSquareChain (H : C(unitInterval × unitInterval, X)) :
    Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of X)) 2 :=
  Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex (H.comp singularSquareFirstCoordinates)) +
    Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex (H.comp singularSquareSecondCoordinates))

/-- The bottom normal edge of a square. -/
def singularSquareBottom (H : C(unitInterval × unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ H (t, 0), by fun_prop⟩

/-- The top normal edge of a square. -/
def singularSquareTop (H : C(unitInterval × unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ H (t, 1), by fun_prop⟩

/-- The right edge with its reversed periodic parameter. -/
def singularSquareRightReverse (H : C(unitInterval × unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ H (1, unitInterval.symm t), by fun_prop⟩

/-- The left edge with its forward periodic parameter. -/
def singularSquareLeft (H : C(unitInterval × unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ H (0, t), by fun_prop⟩

/-- The common diagonal with the same forward parameter in both triangles. -/
def singularSquareDiagonal (H : C(unitInterval × unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ H (t, t), by fun_prop⟩

end HodgeLean.Foundations.Program.G34Native
