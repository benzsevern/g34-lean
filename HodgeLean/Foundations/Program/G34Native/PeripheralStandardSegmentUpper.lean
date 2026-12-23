module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPathHeights

@[expose] public section

/-! # Upper-region straight paths in the full punctured sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A regular straight segment with nonnegative endpoint heights stays above the real axis. -/
theorem peripheral_standard_segment_upper (n : ℕ) (x y : ℂ)
    (h : ∀ t, (peripheralModelSegment x y t : OnePoint ℂ) ∉
      Set.range (peripheralStandardBranch n)) (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardModelSegment n x y h t) := by
  intro t
  rw [peripheral_standard_segment_height]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hx)
    (mul_nonneg t.property.1 hy)

end HodgeLean.Foundations.Program.G34Native
