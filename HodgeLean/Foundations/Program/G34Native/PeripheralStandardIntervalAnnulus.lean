module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalCoordinate
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalSeparation
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalRadii

@[expose] public section

/-! # An annulus separating the actual standard interval marks -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained base point's radius in the endpoint-centered coordinate. -/
def peripheralStandardIntervalBaseRadius (n : ℕ) (a b : Fin (n + 1)) : ℝ :=
  ‖mr_basePoint - peripheralStandardIntervalCenter n a b‖

/-- Every labelled puncture avoids the chosen nonempty annular band. -/
theorem peripheral_standard_interval_annulus_marks (n : ℕ) (a b : Fin (n + 1))
    (j : Fin (n + 2)) (w : ℂ)
    (hw : (w : OnePoint ℂ) =
      peripheralStandardIntervalCoordinate n a b (peripheralStandardBranch n j)) :
    ‖w‖ ≤ peripheralIntervalInner (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ∨
      peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ≤ ‖w‖ := by
  have hr := peripheral_interval_radii (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  by_cases hj : j.val < n + 1
  · let k : Fin (n + 1) := ⟨j.val, hj⟩
    have hj' : peripheralStandardBranch n j =
        ((peripheralStandardMark n k : ℂ) : OnePoint ℂ) := dif_pos hj
    rw [hj', peripheral_standard_interval_coordinate_coe] at hw
    have hw' := OnePoint.coe_injective hw
    subst w
    by_cases hk : a ≤ k ∧ k ≤ b
    · exact Or.inl ((peripheral_standard_interval_inside n a b k hk.1 hk.2).trans hr.1.le)
    · have hk' : k < a ∨ b < k := by omega
      exact Or.inr (hr.2.2.1.le.trans
        (peripheral_standard_interval_outside n a b k hk'))
  · have hj' : peripheralStandardBranch n j = OnePoint.infty := dif_neg hj
    rw [hj', peripheral_standard_interval_coordinate_infty] at hw
    exact False.elim (OnePoint.coe_ne_infty w hw)

/-- The actual retained base point also avoids the same annulus. -/
theorem peripheral_standard_interval_annulus_base (n : ℕ) (a b : Fin (n + 1))
    (w : ℂ) (hw : (w : OnePoint ℂ) =
      peripheralStandardIntervalCoordinate n a b (peripheralStandardBase n)) :
    ‖w‖ ≤ peripheralIntervalInner (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ∨
      peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ≤ ‖w‖ := by
  change (w : OnePoint ℂ) =
    ((mr_basePoint - peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ) at hw
  have hw' := OnePoint.coe_injective hw
  subst w
  exact (peripheral_interval_radii (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2.2.2

end HodgeLean.Foundations.Program.G34Native
