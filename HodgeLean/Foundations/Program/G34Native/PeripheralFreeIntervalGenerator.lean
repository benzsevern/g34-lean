module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeSphereTuple
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Retaining a finite interval action on the actual free basis -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained sphere action restricts to the displayed interval substitution
on the entire free basis. -/
theorem peripheral_free_interval_generator {n : ℕ}
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n)) (a b k : Fin n)
    (hl : s.left = a.castSucc) (hr : s.right = b.castSucc) :
    s.hom (FreeGroup.of k) =
      if a ≤ k ∧ k ≤ b then
        (if s.negative then (peripheralIntervalProduct (peripheralFreeSphereTuple n)
          a.castSucc b.castSucc)⁻¹ else peripheralIntervalProduct (peripheralFreeSphereTuple n)
          a.castSucc b.castSucc) * FreeGroup.of k *
        (if s.negative then (peripheralIntervalProduct (peripheralFreeSphereTuple n)
          a.castSucc b.castSucc)⁻¹ else peripheralIntervalProduct (peripheralFreeSphereTuple n)
          a.castSucc b.castSucc)⁻¹
      else FreeGroup.of k := by
  simpa only [hl, hr, peripheralFreeSphereTuple, Fin.lastCases_castSucc,
    Fin.castSucc_le_castSucc_iff] using s.on_generator k.castSucc

end HodgeLean.Foundations.Program.G34Native
