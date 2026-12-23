module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSlices

@[expose] public section

/-! # Three path portions with the original outer endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Three consecutive parameter portions recover the original path, with the
outer endpoints cast back to the original endpoints only. -/
theorem peripheral_path_three_slices {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : unitInterval) :
    (((peripheralPathSlice p 0 s).cast p.source.symm rfl).trans
      ((peripheralPathSlice p s t).trans
        ((peripheralPathSlice p t 1).cast rfl p.target.symm))).Homotopic p := by
  have h := ((Path.Homotopic.refl (peripheralPathSlice p 0 s)).hcomp
    (peripheral_path_slices_trans p s t 1)).trans
      (peripheral_path_slices_trans p 0 s 1)
  have h' := h.pathCast p.source.symm p.target.symm
  rw [peripheral_path_slice_zero_one] at h'
  convert h' using 1
  apply Path.ext
  funext u
  simp only [Path.trans_apply, Path.cast_coe]

end HodgeLean.Foundations.Program.G34Native
