module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardFaces

@[expose] public section

/-! # Cyclic arc faces in the standard sphere decomposition -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The arc crossing the real axis at the specified standard waist. -/
def peripheralStandardArc (n : ℕ) (i : Fin (n + 2)) : C(unitInterval, OnePoint ℂ) :=
  hg5_face ((⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
    (hg5_wedge (peripheralStandardWaist n i) 0)) 1

/-- Arc faces retain the cyclic successor convention, including the sector through infinity. -/
theorem peripheral_standard_arc_faces (n : ℕ) (i : Fin (n + 2)) :
    hg5_face (peripheralStandardTriangle n (Sum.inl (i, ()))) 1 = peripheralStandardArc n i ∧
      hg5_face (peripheralStandardTriangle n (Sum.inr (i, ()))) 1 =
        peripheralStandardArc n (finRotate (n + 2) i) := by
  constructor
  · by_cases hi : i.val < n + 1
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_pos hi, peripheralStandardArc, hg5_face_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_wedge_face1]
    · have hv : i.val = n + 1 := by omega
      have hu : peripheralStandardWaist n i + 11 / 2 ≠ 0 := by
        dsimp [peripheralStandardWaist]
        rw [hv, Nat.cast_add, Nat.cast_one]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        linarith
      have hk : 2 * (peripheralStandardWaist n i + 11 / 2) = (n : ℝ) + 1 := by
        dsimp [peripheralStandardWaist]
        rw [hv, Nat.cast_add, Nat.cast_one]
        ring
      simp only [peripheralStandardTriangle, dif_neg hi, peripheralStandardArc]
      convert peripheral_cone_wedge_face1 (peripheralStandardWaist n i) 0 hu using 1 <;> simp only [peripheralStandardCone, hk]
  · by_cases hi : i.val < n + 1
    · apply ContinuousMap.ext
      intro t
      simp only [peripheralStandardTriangle, dif_pos hi, peripheralStandardArc, hg5_face_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg5_wedge_face1]
    · have hv : i.val = n + 1 := by omega
      have hrot : (finRotate (n + 2) i).val = 0 := by
        rw [hg_finRotate_val]
        split_ifs <;> omega
      have hu : peripheralStandardWaist n (finRotate (n + 2) i) + 11 / 2 ≠ 0 := by
        dsimp [peripheralStandardWaist]
        rw [hrot, Nat.cast_zero]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        linarith
      have hk : 2 * (peripheralStandardWaist n (finRotate (n + 2) i) + 11 / 2) =
          -((n : ℝ) + 1) := by
        dsimp [peripheralStandardWaist]
        rw [hrot, Nat.cast_zero]
        ring
      simp only [peripheralStandardTriangle, dif_neg hi, peripheralStandardArc]
      convert peripheral_cone_wedge_face1 (peripheralStandardWaist n (finRotate (n + 2) i)) 0 hu using 1 <;>
        simp only [peripheralStandardCone, hk]

#print axioms peripheralStandardArc
#print axioms peripheral_standard_arc_faces

end HodgeLean.Foundations.Program.G34Native
