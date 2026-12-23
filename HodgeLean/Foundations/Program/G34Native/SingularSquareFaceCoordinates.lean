module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareTriangleCoordinates

@[expose] public section

/-! # All six ordered faces of the two singular square triangles -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The first square triangle has right, bottom and diagonal faces in the
specified directions. This fixes the boundary and cap-tail signs. -/
theorem singularSquare_first_face_coordinates (k : Fin 3) (t : unitInterval) :
    singularSquareFirstCoordinates
        (StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm t)) =
      if k = 0 then (1, unitInterval.symm t) else
        if k = 1 then (t, 0) else (t, t) := by
  obtain ⟨h0, h1, h2⟩ := b3Rest2_face_weights t
  fin_cases k
  · change singularSquareFirstCoordinates
      (StdSimplex.map (0 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) =
        (1, unitInterval.symm t)
    apply Prod.ext <;> apply Subtype.ext
    · change (StdSimplex.map (0 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (0 : Fin 3).succAbove _).weights 2 = 1
      rw [h0.2.1, h0.2.2]
      ring
    · exact h0.2.1
  · change singularSquareFirstCoordinates
      (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = (t, 0)
    apply Prod.ext <;> apply Subtype.ext
    · change (StdSimplex.map (1 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (1 : Fin 3).succAbove _).weights 2 = (t : ℝ)
      rw [h1.2.1, h1.2.2, zero_add]
    · exact h1.2.1
  · change singularSquareFirstCoordinates
      (StdSimplex.map (2 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = (t, t)
    apply Prod.ext <;> apply Subtype.ext
    · change (StdSimplex.map (2 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (2 : Fin 3).succAbove _).weights 2 = (t : ℝ)
      rw [h2.2.1, h2.2.2, add_zero]
    · exact h2.2.1

/-- The second square triangle has top, diagonal and left faces, so its
common diagonal has the opposite boundary coefficient. -/
theorem singularSquare_second_face_coordinates (k : Fin 3) (t : unitInterval) :
    singularSquareSecondCoordinates
        (StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm t)) =
      if k = 0 then (t, 1) else if k = 1 then (t, t) else (0, t) := by
  obtain ⟨h0, h1, h2⟩ := b3Rest2_face_weights t
  fin_cases k
  · change singularSquareSecondCoordinates
      (StdSimplex.map (0 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = (t, 1)
    apply Prod.ext <;> apply Subtype.ext
    · exact h0.2.2
    · change (StdSimplex.map (0 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (0 : Fin 3).succAbove _).weights 2 = 1
      rw [h0.2.1, h0.2.2]
      ring
  · change singularSquareSecondCoordinates
      (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = (t, t)
    apply Prod.ext <;> apply Subtype.ext
    · exact h1.2.2
    · change (StdSimplex.map (1 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (1 : Fin 3).succAbove _).weights 2 = (t : ℝ)
      rw [h1.2.1, h1.2.2, zero_add]
  · change singularSquareSecondCoordinates
      (StdSimplex.map (2 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = (0, t)
    apply Prod.ext <;> apply Subtype.ext
    · exact h2.2.2
    · change (StdSimplex.map (2 : Fin 3).succAbove _).weights 1 +
        (StdSimplex.map (2 : Fin 3).succAbove _).weights 2 = (t : ℝ)
      rw [h2.2.1, h2.2.2, add_zero]

end HodgeLean.Foundations.Program.G34Native
