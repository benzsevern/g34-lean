module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusBased

@[expose] public section

/-! # A nonempty annular band avoiding a prescribed base radius -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Choose the inner radius on the side of the midpoint away from the base radius. -/
def peripheralIntervalInner (R t : ℝ) : ℝ :=
  R + if t ≤ R + 1 / 2 then 5 / 8 else 1 / 4

/-- The outer radius is separated from the inner radius and the neighboring marks. -/
def peripheralIntervalOuter (R t : ℝ) : ℝ :=
  R + if t ≤ R + 1 / 2 then 3 / 4 else 3 / 8

/-- Both radii lie strictly within the unit gap, and the base radius avoids the band. -/
theorem peripheral_interval_radii (R t : ℝ) :
    R < peripheralIntervalInner R t ∧
      peripheralIntervalInner R t < peripheralIntervalOuter R t ∧
      peripheralIntervalOuter R t < R + 1 ∧
      (t ≤ peripheralIntervalInner R t ∨ peripheralIntervalOuter R t ≤ t) := by
  unfold peripheralIntervalInner peripheralIntervalOuter
  split_ifs with ht <;> constructor
  · linarith
  · constructor
    · linarith
    · constructor
      · linarith
      · exact Or.inl (by linarith)
  · linarith
  · constructor
    · linarith
    · constructor
      · linarith
      · exact Or.inr (by linarith)

end HodgeLean.Foundations.Program.G34Native
