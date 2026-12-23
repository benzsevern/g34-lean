module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeFace

@[expose] public section

/-! # Face compatibility of the arbitrary-rank sphere triangles -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The two triangles in a sector have the same two faces ending at its puncture. -/
theorem peripheral_standard_sector_faces (n : ℕ) (i : Fin (n + 2)) :
    hg5_face (peripheralStandardTriangle n (Sum.inr (i, ()))) 0 =
        hg5_face (peripheralStandardTriangle n (Sum.inl (i, ()))) 0 ∧
      hg5_face (peripheralStandardTriangle n (Sum.inr (i, ()))) 2 =
        hg5_face (peripheralStandardTriangle n (Sum.inl (i, ()))) 2 := by
  by_cases hi : i.val < n + 1
  · constructor
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_pos hi, hg5_face_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_wedge_face0]
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_pos hi, hg5_face_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_wedge_face2]
  · constructor
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_neg hi, hg5_face_apply,
        peripheralStandardCone, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_coneFun_face0]
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_neg hi, hg5_face_apply,
        peripheralStandardCone, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_coneFun_face2]

#print axioms peripheral_standard_sector_faces

end HodgeLean.Foundations.Program.G34Native
