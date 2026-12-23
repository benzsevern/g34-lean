module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingDisplacement
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveCircleMap

@[expose] public section

/-! # Branch normalization on the two sides of its specified cut -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inside the chosen half-open interval the branch retains the real value. -/
theorem circleBranch_coe_of_mem (cut x : ℝ) (hx : x ∈ Set.Ico cut (cut + 1)) :
    circleBranch cut (x : UnitAddCircle) = x := by
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)

/-- Immediately below the cut the normalized branch adds exactly one. -/
theorem circleBranch_coe_of_below (cut x : ℝ)
    (hx : cut - 1 ≤ x) (hxc : x < cut) :
    circleBranch cut (x : UnitAddCircle) = x + 1 := by
  have hm : x + 1 ∈ Set.Ico cut (cut + 1) := ⟨by linarith, by linarith⟩
  have he : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    simpa using unitAddCircle_coe_add_int x 1
  rw [← he]
  exact circleBranch_coe_of_mem cut (x + 1) hm

end HodgeLean.Foundations.Program.G34Native
