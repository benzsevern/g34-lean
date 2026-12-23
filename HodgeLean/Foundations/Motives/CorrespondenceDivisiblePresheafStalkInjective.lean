module

public import HodgeLean.Foundations.Motives.CorrespondenceDivisibleStalk
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctor
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

/-! # Injective stalks from integer division in sections
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Sectionwise integer division makes every actual additive presheaf stalk injective. -/
theorem additivePresheafStalk_injective_of_divisible (Y : TopCat.{0})
    (F : TopCat.Presheaf AddCommGrpCat.{0} Y) [∀ U, DivisibleBy (F.obj U) ℤ] (x : Y) :
    Injective ((additivePresheafStalkFunctor Y x).obj F) := by
  letI : DivisibleBy (F.stalk x) ℤ := additivePresheafStalkDivisible Y F x
  change Injective (F.stalk x)
  exact AddCommGrpCat.injective_of_divisible (F.stalk x)

end HodgeLean.Foundations.Motives
