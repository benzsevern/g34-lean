module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInfinityModel
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapBoundaryComparison

@[expose] public section

/-! # The literal infinity class of the fixed clockwise model circle -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Reversing the full finite-block circle gives the literal final standard entry. -/
theorem peripheral_standard_infinity_model_represents (n : ℕ) :
    let k := (peripheralStandardExteriorBasePath n).trans (peripheralStandardInfinityModelStem n)
    FundamentalGroup.fromPath ⟦k.trans ((peripheralStandardInfinityModelCircle n).trans k.symm)⟧ =
      peripheralStandardTuple n (Fin.last (n + 1)) := by
  let k := (peripheralStandardExteriorBasePath n).trans (peripheralStandardInfinityModelStem n)
  let c := peripheralStandardGapCircle n 0 (Fin.last n) _ (peripheral_standard_infinity_model_radius n).1.le
    (peripheral_standard_infinity_model_radius n).2.1 (peripheral_standard_infinity_model_radius n).2.2
  have h := peripheral_standard_gap_boundary_comparison (0 : Fin (n + 1)) (Fin.last n) (Fin.zero_le _)
    _ (peripheral_standard_infinity_model_radius n).1
    (peripheral_standard_infinity_model_radius n).2.1 (peripheral_standard_infinity_model_radius n).2.2
  have hc := congrArg FundamentalGroup.fromPath (Quotient.sound h)
  let K : FundamentalGroupoid.mk (peripheralStandardBase n) ⟶
      FundamentalGroupoid.mk (peripheralStandardInfinityModelPoint n) := ⟦k⟧
  let C : FundamentalGroupoid.mk (peripheralStandardInfinityModelPoint n) ⟶
      FundamentalGroupoid.mk (peripheralStandardInfinityModelPoint n) := ⟦c⟧
  let P : FundamentalGroupoid.mk (peripheralStandardBase n) ⟶
      FundamentalGroupoid.mk (peripheralStandardOther n) := ⟦peripheralStandardPath n 0⟧
  let R : FundamentalGroupoid.mk (peripheralStandardBase n) ⟶
      FundamentalGroupoid.mk (peripheralStandardOther n) := ⟦peripheralStandardPath n (Fin.last (n + 1))⟧
  have he : K ≫ C ≫ Groupoid.inv K = P ≫ Groupoid.inv R :=
    congrArg (fun g => g.asHom) hc
  have he' := congrArg Groupoid.inv he
  unfold peripheralStandardTuple
  rw [finRotate_last]
  apply End.ext
  change K ≫ Groupoid.inv C ≫ Groupoid.inv K = R ≫ Groupoid.inv P
  simpa [Groupoid.inv_eq_inv, Category.assoc] using he'

end HodgeLean.Foundations.Program.G34Native
