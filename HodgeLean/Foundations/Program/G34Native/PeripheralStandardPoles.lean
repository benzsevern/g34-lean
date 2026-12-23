module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardArcFaces

@[expose] public section

/-! # The common endpoints of the standard regular arcs -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- Every standard arc has the same two endpoints, independently of its real crossing point. -/
theorem peripheral_standard_arc_endpoints (n : ℕ) (i j : Fin (n + 2)) :
    peripheralStandardArc n i 0 = peripheralStandardArc n j 0 ∧
      peripheralStandardArc n i 1 = peripheralStandardArc n j 1 := by
  constructor <;> norm_num [peripheralStandardArc, hg5_face_apply, hg5_wedge]

/-- The A-triangles retain the same two regular vertices at every sector. -/
theorem peripheral_standard_poles (n : ℕ) (i j : Fin (n + 2)) :
    peripheralStandardTriangle n (Sum.inl (i, ())) (StdSimplex.single 0) =
        peripheralStandardTriangle n (Sum.inl (j, ())) (StdSimplex.single 0) ∧
      peripheralStandardTriangle n (Sum.inl (i, ())) (StdSimplex.single 2) =
        peripheralStandardTriangle n (Sum.inl (j, ())) (StdSimplex.single 2) := by
  have hi0 := (hg5_face_vertex (peripheralStandardTriangle n (Sum.inl (i, ())))).2.2.1
  have hj0 := (hg5_face_vertex (peripheralStandardTriangle n (Sum.inl (j, ())))).2.2.1
  have hi2 := (hg5_face_vertex (peripheralStandardTriangle n (Sum.inl (i, ())))).2.2.2.1
  have hj2 := (hg5_face_vertex (peripheralStandardTriangle n (Sum.inl (j, ())))).2.2.2.1
  have hi := (peripheral_standard_arc_faces n i).1
  have hj := (peripheral_standard_arc_faces n j).1
  rw [hi] at hi0 hi2
  rw [hj] at hj0 hj2
  exact ⟨hi0.symm.trans ((peripheral_standard_arc_endpoints n i j).1.trans hj0),
    hi2.symm.trans ((peripheral_standard_arc_endpoints n i j).2.trans hj2)⟩

#print axioms peripheral_standard_poles
#print axioms peripheral_standard_arc_endpoints

end HodgeLean.Foundations.Program.G34Native
