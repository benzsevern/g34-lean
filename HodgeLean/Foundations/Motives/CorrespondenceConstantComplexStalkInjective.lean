module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceDivisiblePresheafStalkInjective
public import HodgeLean.Foundations.Motives.CorrespondenceVectorSpaceDivisibility
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctorAdditive
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

/-! # Injective stalks of actual characteristic-zero constant complexes
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Every term of the actual constant presheaf complex has injective additive stalks in characteristic zero. -/
theorem constantAdditivePresheafComplex_stalk_injective (R : Type) [Field R] [CharZero R]
    (Y : TopCat.{0}) (n : ℕ) (x : Y) :
    Injective ((additivePresheafStalkFunctor Y x).obj
      ((constantAdditivePresheafComplex Y (AddCommGrpCat.of R)).X n)) := by
  by_cases hn : n = 0
  · subst n
    letI : ∀ U, DivisibleBy ((TopCat.Presheaf.const Y (AddCommGrpCat.of R)).obj U) ℤ :=
      fun _ => vectorSpaceIntegerDivision R R
    exact additivePresheafStalk_injective_of_divisible Y (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) x
  · apply IsZero.injective
    exact (additivePresheafStalkFunctor Y x).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (TopCat.Presheaf.const Y (AddCommGrpCat.of R)) n hn)

end HodgeLean.Foundations.Motives
