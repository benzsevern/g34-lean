module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUpperCircleComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapBoundaryComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalBoundaryPath
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorModelStem

@[expose] public section

/-! # Literal finite peripheral classes of the small model circles -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The small upper circle endpoint for a singleton block. -/
def peripheralStandardSmallPoint (n : ℕ) (j : Fin (n + 1)) :=
  peripheralStandardGapTop n j j (1 / 8) (by norm_num)
    (by norm_num [peripheralStandardIntervalRadius])
    (by norm_num [peripheralStandardIntervalRadius])

/-- The positive eighth-unit circle for a finite standard mark. -/
def peripheralStandardSmallCircle (n : ℕ) (j : Fin (n + 1)) :
    Path (peripheralStandardSmallPoint n j) (peripheralStandardSmallPoint n j) :=
  peripheralStandardGapCircle n j j (1 / 8) (by norm_num)
    (by norm_num [peripheralStandardIntervalRadius])
    (by norm_num [peripheralStandardIntervalRadius])

/-- The common-height upper approach to a finite small circle. -/
def peripheralStandardSmallApproach (n : ℕ) (j : Fin (n + 1)) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardSmallPoint n j) :=
  peripheralStandardModelApproach n j j (1 / 8) (by norm_num)
    (by norm_num [peripheralStandardIntervalRadius])
    (by norm_num [peripheralStandardIntervalRadius])

/-- Every upper approach to this small circle retains the literal finite generator. -/
theorem peripheral_standard_small_circle_represents (n : ℕ) (j : Fin (n + 1))
    (k : Path (peripheralStandardBase n) (peripheralStandardSmallPoint n j))
    (hk : ∀ t, 0 ≤ peripheralStandardHeight n (k t)) :
    FundamentalGroup.fromPath ⟦k.trans ((peripheralStandardSmallCircle n j).trans k.symm)⟧ =
      peripheralStandardTuple n j.castSucc := by
  have h := peripheral_standard_upper_circle_comparison j j le_rfl (1 / 8)
    (by norm_num) (by norm_num [peripheralStandardIntervalRadius])
    (by norm_num [peripheralStandardIntervalRadius]) k hk
  have he := congrArg FundamentalGroup.fromPath (Quotient.sound h)
  rw [← peripheral_standard_interval_boundary_path n j j le_rfl,
    peripheral_interval_product_singleton] at he
  exact he

/-- The singleton midpoint is the literal marked real point. -/
theorem peripheral_standard_singleton_center (n : ℕ) (j : Fin (n + 1)) :
    peripheralStandardIntervalCenter n j j = (peripheralStandardMark n j : ℂ) := by
  dsimp [peripheralStandardIntervalCenter]
  push_cast
  ring

/-- The singleton-circle endpoint equals the finite model-stem endpoint. -/
theorem peripheral_standard_small_point_eq (n : ℕ) (j : Fin (n + 1)) :
    peripheralStandardSmallPoint n j =
      peripheralStandardModelStemPoint n j (1 / 8) (by norm_num) := by
  apply Subtype.ext
  change ((peripheralStandardIntervalCenter n j j + (1 / 8 : ℝ) * Complex.I : ℂ) : OnePoint ℂ) = _
  rw [peripheral_standard_singleton_center]
  rfl

/-- Every standard interval twist fixes the whole finite small circle pointwise. -/
theorem peripheral_standard_small_circle_fixed (n : ℕ) (a b j : Fin (n + 1))
    (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardSmallCircle n j t : OnePoint ℂ) = peripheralStandardSmallCircle n j t := by
  change (peripheralStandardIntervalTwist n a b).sphere
    (peripheralStandardGapCirclePoint n j j (1 / 8) t : OnePoint ℂ) = _
  apply peripheral_standard_interval_twist_fixed_disk n a b j
  have h := (peripheral_standard_gap_circle_norm n j j (1 / 8) (by norm_num) t).le
  rwa [peripheral_standard_singleton_center] at h

end HodgeLean.Foundations.Program.G34Native
