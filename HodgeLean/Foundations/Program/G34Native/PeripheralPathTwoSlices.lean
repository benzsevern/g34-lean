module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSlices

@[expose] public section

/-! # Splitting a path while retaining its original outer endpoints -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The two portions at a parameter recover the original path up to homotopy. -/
theorem peripheral_path_two_slices {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s : unitInterval) :
    (((peripheralPathSlice p 0 s).cast p.source.symm rfl).trans
      ((peripheralPathSlice p s 1).cast rfl p.target.symm)).Homotopic p := by
  have h := (peripheral_path_slices_trans p 0 s 1).pathCast p.source.symm p.target.symm
  rw [peripheral_path_slice_zero_one] at h
  convert h using 1
  apply Path.ext
  funext u
  simp only [Path.trans_apply, Path.cast_coe]

end HodgeLean.Foundations.Program.G34Native
