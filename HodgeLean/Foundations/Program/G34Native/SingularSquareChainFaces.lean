module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareChain

@[expose] public section

/-! # Actual path identities for the six singular square faces -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The first triangle's singular faces are exactly its specified square paths. -/
theorem singularSquare_first_face {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) (k : Fin 3) :
    hg5_face (H.comp singularSquareFirstCoordinates) k =
      if k = 0 then singularSquareRightReverse H else
        if k = 1 then singularSquareBottom H else singularSquareDiagonal H := by
  ext t
  change H (singularSquareFirstCoordinates
    (StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm t))) = _
  rw [singularSquare_first_face_coordinates]
  fin_cases k <;> rfl

/-- The second triangle's singular faces are exactly the top, common diagonal
and left paths. -/
theorem singularSquare_second_face {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) (k : Fin 3) :
    hg5_face (H.comp singularSquareSecondCoordinates) k =
      if k = 0 then singularSquareTop H else
        if k = 1 then singularSquareDiagonal H else singularSquareLeft H := by
  ext t
  change H (singularSquareSecondCoordinates
    (StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm t))) = _
  rw [singularSquare_second_face_coordinates]
  fin_cases k <;> rfl

end HodgeLean.Foundations.Program.G34Native
