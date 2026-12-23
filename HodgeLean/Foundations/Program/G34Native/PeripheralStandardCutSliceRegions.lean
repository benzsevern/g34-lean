module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPathHeights
public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSlices

@[expose] public section

/-! # Upper and lower portions of the literal standard cuts -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The two standard-cut portions lie in their corresponding weak half-planes. -/
theorem peripheral_standard_cut_slice_regions (n : ℕ) (i : Fin (n + 2)) :
    (∀ t, 0 ≤ peripheralStandardHeight n
      (peripheralPathSlice (peripheralStandardPath n i) 0 ⟨1 / 2, by norm_num⟩ t)) ∧
    (∀ t, peripheralStandardHeight n
      (peripheralPathSlice (peripheralStandardPath n i) ⟨1 / 2, by norm_num⟩ 1 t) ≤ 0) := by
  constructor
  · intro t
    change 0 ≤ peripheralStandardHeight n
      (peripheralStandardPath n i (Set.Icc.convexComb 0 ⟨1 / 2, by norm_num⟩ t))
    rw [peripheral_standard_cut_height]
    change 0 ≤ 10 * (1 - 2 * ((1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 2)))
    nlinarith [t.property.2]
  · intro t
    change peripheralStandardHeight n
      (peripheralStandardPath n i (Set.Icc.convexComb ⟨1 / 2, by norm_num⟩ 1 t)) ≤ 0
    rw [peripheral_standard_cut_height]
    change 10 * (1 - 2 * ((1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * 1)) ≤ 0
    nlinarith [t.property.1]

end HodgeLean.Foundations.Program.G34Native
