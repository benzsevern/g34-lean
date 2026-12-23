module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardHeight
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelApproachFixed

@[expose] public section

/-! # Fixed exterior points described by their actual affine height -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every point whose affine height is beyond the outer radius is fixed by the twist. -/
theorem peripheral_standard_height_above_outer_fixed (n : ℕ) (a b : Fin (n + 1))
    (v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
    (hv : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ peripheralStandardHeight n v) :
    (peripheralStandardIntervalTwist n a b).punctured v = v := by
  let J := Classical.choose (peripheral_standard_affine_homeomorph n)
  have hJ := Classical.choose_spec (peripheral_standard_affine_homeomorph n)
  have he : (v : OnePoint ℂ) = ((-(J.symm v : ℂ) : ℂ) : OnePoint ℂ) :=
    (congrArg Subtype.val (J.apply_symm_apply v)).symm.trans (hJ (J.symm v))
  apply Subtype.ext
  change (peripheralStandardIntervalTwist n a b).sphere (v : OnePoint ℂ) = v
  rw [he]
  exact peripheral_standard_above_outer_fixed n a b _ hv

end HodgeLean.Foundations.Program.G34Native
