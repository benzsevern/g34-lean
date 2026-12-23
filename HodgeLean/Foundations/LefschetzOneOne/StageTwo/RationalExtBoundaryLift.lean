module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalExtRepresentativeLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtCoefficientComposition

@[expose] public section

/-! Actual rational degree-one extension boundaries in the fixed injective model. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CochainComplex HomComplex AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
local instance (T : TopCat.{0}) : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat T) :=
  HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (rationalConstantInjectiveComplex T).IsKInjective :=
  CochainComplex.isKInjective_of_injective _ 0

/-- An actual degree-one rational Ext representative has the positive quotient differential as its degree-two extension action.
Source: Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem rationalExt_boundary_lift (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)]
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat T)) (hS : S.ShortExact)
    (e : Abelian.Ext.{0} S.X₁ 𝓒[T; AddCommGrpCat.of ℚ] 1)
    (b : S.X₂ ⟶ (rationalConstantInjectiveComplex T).X 1)
    (z : S.X₁ ⟶ (rationalConstantInjectiveComplex T).X 1)
    (w : S.X₃ ⟶ (rationalConstantInjectiveComplex T).X 2)
    (hz : z ≫ (rationalConstantInjectiveComplex T).d 1 2 = 0)
    (hw : w ≫ (rationalConstantInjectiveComplex T).d 2 3 = 0)
    (he : rationalInjectiveExtCocycleEquiv T S.X₁ 1 e =
      CohomologyClass.mk (Cocycle.fromSingleMk z (zero_add 1) 2 rfl hz))
    (hb : S.f ≫ b = z)
    (hd : S.g ≫ w = b ≫ (rationalConstantInjectiveComplex T).d 1 2) :
    rationalInjectiveExtCocycleEquiv T S.X₃ 2 (hS.extClass.comp e rfl) =
      CohomologyClass.mk (Cocycle.fromSingleMk w (zero_add 2) 3 rfl hw) := by
  rw [rationalInjectiveExtCocycleEquiv_apply] at he ⊢
  rw [ext_comp_augmentation]
  have h := extClass_representative_lift S hS (rationalConstantInjectiveComplex T) 1
    _ b z w hz hw he hb hd
  change kInjectiveDerivedHomAddEquivCohomologyClass _ _ 2 _ =
    CohomologyClass.mk ((2 : ℤ).negOnePow •
      Cocycle.fromSingleMk w (zero_add 2) 3 rfl hw) at h
  rw [Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul] at h
  exact h

#print axioms rationalExt_boundary_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
