module

public import HodgeLean.Foundations.Motives.CorrespondenceDivisiblePresheafStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceVectorSpaceDivisibility
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain

@[expose] public section

/-! # Injective stalks of actual characteristic-zero singular cochains
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Singular cochain presheaves over a characteristic-zero field have injective additive stalks. -/
theorem singularCochainPresheaf_stalk_injective (R : Type) [Field R] [CharZero R]
    (Y : TopCat.{0}) (n : ℕ) (x : Y) :
    Injective ((additivePresheafStalkFunctor Y x).obj
      (AlgebraicTopology.Singular.singularCochainPresheaf R Y n)) := by
  let F := AlgebraicTopology.Singular.singularCochainPresheaf R Y n
  letI : ∀ U, DivisibleBy (F.obj U) ℤ := fun U =>
    vectorSpaceIntegerDivision R (AlgebraicTopology.Singular.OpenCochains R Y U n)
  exact additivePresheafStalk_injective_of_divisible Y F x

end HodgeLean.Foundations.Motives
