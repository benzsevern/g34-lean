module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzRelations

@[expose] public section

/-! # A conjugated square from the local full twist -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The braid relation expresses a conjugated square using two inverse squares
and the positive three-strand full twist.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure braid generators. -/
theorem peripheral_braid_square_factorization {G : Type*} [Group G] (a b : G)
    (h : a * b * a = b * a * b) :
    b * a * a * b⁻¹ = (a * a)⁻¹ * (a * b * a * b * a * b) * (b * b)⁻¹ := by
  have heq : a * b * a * b * a * b = a * a * b * a * a * b := by
    calc
      _ = a * (b * a * b) * a * b := by group
      _ = a * (a * b * a) * a * b := by rw [← h]
      _ = _ := by group
  rw [heq]
  group

end HodgeLean.Foundations.Program.G34Native
