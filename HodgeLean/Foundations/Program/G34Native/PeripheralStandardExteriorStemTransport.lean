module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBlockPathRegions
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardSmallPointFixed
public import HodgeLean.Foundations.Program.G34Native.PeripheralFixedStemBaseTransport

@[expose] public section

/-! # The common original-base loop for each exterior finite model stem -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Exterior finite stems contribute only the common base-transport loop. -/
theorem peripheral_standard_exterior_stem_transport {n : ℕ} (a b j : Fin (n + 1))
    (hj : j < a ∨ b < j) :
    let k := peripheralStandardBlockExteriorStem j
    let t := peripheralStandardExteriorBasePath n
    (((t.trans k).map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheralStandardIntervalTwist n a b).punctured_base.symm
      (peripheral_standard_small_point_fixed n a b j).symm).Homotopic
      ((peripheralStandardModelOuterLoop n a b).trans (t.trans k)) := by
  apply peripheral_fixed_stem_base_transport
    (⟨(peripheralStandardIntervalTwist n a b).punctured,
      (peripheralStandardIntervalTwist n a b).punctured.continuous⟩ : C(_, _))
    (peripheralStandardIntervalTwist n a b).punctured_base
    (peripheral_standard_exterior_base_punctured_fixed n a b)
    (peripheral_standard_small_point_fixed n a b j)
  intro u
  apply Subtype.ext
  exact peripheral_standard_block_exterior_stem_fixed a b j hj u

end HodgeLean.Foundations.Program.G34Native
