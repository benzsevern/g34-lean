module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardRealGapPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCircleRightPoint
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPathHeights
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterModelBoundary

@[expose] public section

/-! # Real connectors from the standard waists to a block circle -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The left waist and the left circle intersection are joined within the left real gap. -/
def peripheralStandardBoundaryLeftConnector {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (r : ℝ) (hr : 0 < r)
    (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardPath n a.castSucc ⟨1 / 2, by norm_num⟩)
      (peripheralStandardGapCircle n a b r hr.le hin hout ⟨1 / 4, by norm_num⟩) := by
  let R := peripheralStandardIntervalRadius a b
  have hR : 0 ≤ R := peripheral_standard_interval_radius_nonneg a b hab
  exact (peripheralStandardRealGapPath n a b (-1) (by norm_num)
    (R + 1 / 2) r (by linarith) hr.le (by linarith) (by linarith) hin hout).cast
    (by
      apply Subtype.ext
      rw [peripheral_standard_cut_midpoint]
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      rw [← (peripheral_standard_boundary_waists n a b).1]
      dsimp [R]
      push_cast
      ring)
    (by
      apply Subtype.ext
      change (peripheralStandardGapCirclePoint n a b r ⟨1 / 4, by norm_num⟩ : OnePoint ℂ) = _
      rw [peripheral_standard_model_positive_quarter]
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      push_cast
      ring)

/-- The final regular waist and the right circle intersection are joined in the right gap. -/
def peripheralStandardBoundaryRightConnector {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (r : ℝ) (hr : 0 < r)
    (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardPath n b.succ ⟨1 / 2, by norm_num⟩)
      (peripheralStandardGapCircle n a b r hr.le hin hout ⟨3 / 4, by norm_num⟩) := by
  let R := peripheralStandardIntervalRadius a b
  have hR : 0 ≤ R := peripheral_standard_interval_radius_nonneg a b hab
  exact (peripheralStandardRealGapPath n a b 1 (by norm_num)
    (R + 1 / 2) r (by linarith) hr.le (by linarith) (by linarith) hin hout).cast
    (by
      apply Subtype.ext
      rw [peripheral_standard_cut_midpoint]
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      rw [← (peripheral_standard_boundary_waists n a b).2]
      dsimp [R]
      push_cast
      ring)
    (by
      apply Subtype.ext
      change (peripheralStandardGapCirclePoint n a b r ⟨3 / 4, by norm_num⟩ : OnePoint ℂ) = _
      rw [peripheral_standard_model_positive_three_quarters]
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      push_cast
      ring)

/-- Both gap connectors have zero height at every parameter value. -/
theorem peripheral_standard_boundary_connector_heights {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (r : ℝ) (hr : 0 < r)
    (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    (∀ t, peripheralStandardHeight n (peripheralStandardBoundaryLeftConnector a b hab r hr hin hout t) = 0) ∧
    (∀ t, peripheralStandardHeight n (peripheralStandardBoundaryRightConnector a b hab r hr hin hout t) = 0) := by
  constructor
  · intro t
    change peripheralStandardHeight n (peripheralStandardModelSegment n _ _ _ t) = 0
    rw [peripheral_standard_segment_height]
    simp [peripheralStandardIntervalCenter]
  · intro t
    change peripheralStandardHeight n (peripheralStandardModelSegment n _ _ _ t) = 0
    rw [peripheral_standard_segment_height]
    simp [peripheralStandardIntervalCenter]

end HodgeLean.Foundations.Program.G34Native
