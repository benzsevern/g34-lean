module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorBase
public import HodgeLean.Foundations.Program.G34Native.PeripheralStemBaseTransport

@[expose] public section

/-! # Retaining the original base in the exterior stem model -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The exterior model base is fixed in the full punctured sphere. -/
theorem peripheral_standard_exterior_base_punctured_fixed (n : ℕ) (a b : Fin (n + 1)) :
    (peripheralStandardIntervalTwist n a b).punctured (peripheralStandardExteriorBase n) =
      peripheralStandardExteriorBase n :=
  Subtype.ext (peripheral_standard_exterior_base_fixed n a b)

/-- The single outer loop contributed by moving to the exterior model base. -/
def peripheralStandardModelOuterLoop (n : ℕ) (a b : Fin (n + 1)) :
    Path (peripheralStandardBase n) (peripheralStandardBase n) :=
  (((peripheralStandardExteriorBasePath n).map
      (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheralStandardIntervalTwist n a b).punctured_base.symm
      (peripheral_standard_exterior_base_punctured_fixed n a b).symm).trans
    (peripheralStandardExteriorBasePath n).symm

/-- A model stem comparison transports to the retained base with the same
outer loop for every endpoint and every local boundary prefix. -/
theorem peripheral_standard_model_stem_transport (n : ℕ) (a b : Fin (n + 1))
    {z : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)}}
    (hz : (peripheralStandardIntervalTwist n a b).punctured z = z)
    (k : Path (peripheralStandardExteriorBase n) z)
    (l : Path (peripheralStandardExteriorBase n) (peripheralStandardExteriorBase n))
    (h : ((k.map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheral_standard_exterior_base_punctured_fixed n a b).symm hz.symm).Homotopic
        (l.trans k)) :
    ((((peripheralStandardExteriorBasePath n).trans k).map
        (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
        (peripheralStandardIntervalTwist n a b).punctured_base.symm hz.symm).Homotopic
      (((peripheralStandardModelOuterLoop n a b).trans
        ((peripheralStandardExteriorBasePath n).trans
          (l.trans (peripheralStandardExteriorBasePath n).symm))).trans
        ((peripheralStandardExteriorBasePath n).trans k)) := by
  exact peripheral_mapped_stem_prefix_base_transport
    ⟨(peripheralStandardIntervalTwist n a b).punctured,
      (peripheralStandardIntervalTwist n a b).punctured.continuous⟩
    (peripheralStandardIntervalTwist n a b).punctured_base
    (peripheral_standard_exterior_base_punctured_fixed n a b) hz
    (peripheralStandardExteriorBasePath n) k l h

end HodgeLean.Foundations.Program.G34Native
