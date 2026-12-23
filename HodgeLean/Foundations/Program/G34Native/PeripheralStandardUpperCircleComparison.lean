module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapBoundaryComparison

@[expose] public section

/-! # Independence of the upper approach to a block circle -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Any upper stem to a positive gap circle gives the same literal block boundary. -/
theorem peripheral_standard_upper_circle_comparison {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (r : ℝ) (hr : 0 < r)
    (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1)
    (k : Path (peripheralStandardBase n) (peripheralStandardGapTop n a b r hr.le hin hout))
    (hk : ∀ t, 0 ≤ peripheralStandardHeight n (k t)) :
    (k.trans ((peripheralStandardGapCircle n a b r hr.le hin hout).trans k.symm)).Homotopic
      ((peripheralStandardPath n a.castSucc).trans (peripheralStandardPath n b.succ).symm) := by
  let s := (peripheralStandardExteriorBasePath n).trans
    (peripheralStandardModelApproach n a b r hr hin hout)
  have hs : k.Homotopic s := by
    apply peripheral_standard_height_paths_homotopic _ _ 1 (by norm_num)
    · simpa only [one_mul] using hk
    · simpa only [one_mul, s] using peripheral_standard_boundary_approach_upper n a b r hr hin hout
  exact (hs.hcomp ((Path.Homotopic.refl _).hcomp hs.symm₂)).trans
    (peripheral_standard_gap_boundary_comparison a b hab r hr hin hout)

end HodgeLean.Foundations.Program.G34Native
