module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassRepresentativeLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalInjectiveExtCocycleEquiv

@[expose] public section

/-! The fixed rational augmentation and actual extension action. -/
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

/-- Evaluation of the fixed rational Ext comparison retains its literal coefficient augmentation.
Source: Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem rationalInjectiveExtCocycleEquiv_apply (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)]
    (P : TopCat.Sheaf AddCommGrpCat T) (n : ℕ)
    (e : Abelian.Ext.{0} P 𝓒[T; AddCommGrpCat.of ℚ] n) :
    rationalInjectiveExtCocycleEquiv T P n e =
      kInjectiveDerivedHomAddEquivCohomologyClass _ (rationalConstantInjectiveComplex T) (n : ℤ)
        (e.hom ≫ (CategoryTheory.shiftFunctor _ (n : ℤ)).map
          (DerivedCategory.Q.map (TopCat.Sheaf.injectiveResolutionAugmentation T
            𝓒[T; AddCommGrpCat.of ℚ]))) := by
  let ι := TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ]
  have h1 : (isoHomCongrAddEquiv (Iso.refl _)
      ((CategoryTheory.shiftFunctor (DerivedCategory _) (n : ℤ)).mapIso
        (asIso (DerivedCategory.Q.map ι)))) e.hom =
      e.hom ≫ (CategoryTheory.shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ι) := by
    rw [isoHomCongrAddEquiv_apply, Iso.refl_inv, Category.id_comp,
      Functor.mapIso_hom, asIso_hom]
  dsimp only [rationalInjectiveExtCocycleEquiv, AddEquiv.trans_apply]
  rw [Abelian.Ext.homAddEquiv_apply]
  erw [h1]
  rfl

#print axioms rationalInjectiveExtCocycleEquiv_apply
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
