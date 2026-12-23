module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInfinityModelClass
public import HodgeLean.Foundations.Program.G34Native.PeripheralFixedStemBaseTransport

@[expose] public section

/-! # The common base-transport loop for the infinity representative -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained infinity-circle endpoint is fixed by every finite block twist. -/
theorem peripheral_standard_infinity_model_point_fixed (n : ℕ) (a b : Fin (n + 1)) :
    (peripheralStandardIntervalTwist n a b).punctured (peripheralStandardInfinityModelPoint n) =
      peripheralStandardInfinityModelPoint n := by
  simpa only [Path.target] using peripheral_standard_infinity_model_stem_fixed n a b 1

/-- The infinity stem contributes the same common loop as the exterior finite stems. -/
theorem peripheral_standard_infinity_stem_transport (n : ℕ) (a b : Fin (n + 1)) :
    let k := (peripheralStandardExteriorBasePath n).trans (peripheralStandardInfinityModelStem n)
    ((k.map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheralStandardIntervalTwist n a b).punctured_base.symm
      (peripheral_standard_infinity_model_point_fixed n a b).symm).Homotopic
      ((peripheralStandardModelOuterLoop n a b).trans k) :=
  peripheral_fixed_stem_base_transport
    (⟨(peripheralStandardIntervalTwist n a b).punctured,
      (peripheralStandardIntervalTwist n a b).punctured.continuous⟩ : C(_, _))
    (peripheralStandardIntervalTwist n a b).punctured_base
    (peripheral_standard_exterior_base_punctured_fixed n a b)
    (peripheral_standard_infinity_model_point_fixed n a b)
    (peripheralStandardExteriorBasePath n) (peripheralStandardInfinityModelStem n)
    (peripheral_standard_infinity_model_stem_fixed n a b)

end HodgeLean.Foundations.Program.G34Native
