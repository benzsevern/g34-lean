module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveQuotientIntegerCocycle
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassAugmentationLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtendedAugmentationComponent

@[expose] public section

/-! The specified injective quotient extension under the actual coefficient augmentation. -/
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

/-- The actual fixed injective quotient extension represents the negative specified integer-indexed quotient cocycle after the coefficient augmentation.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Bredon, Sheaf Theory, III.1. -/
theorem injectiveZeroQuotient_integer_extClass (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)] :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor _ 0).obj (injectiveZeroQuotientSequence T).X₃)
      (rationalConstantInjectiveComplex T) 1
      ((injectiveZeroQuotient_shortExact T).extClass.hom ≫
        (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map
          (TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ]))) =
    CohomologyClass.mk (-Cocycle.fromSingleMk (injectiveQuotientIntegerOne T)
      (zero_add 1) 2 rfl (injectiveQuotientIntegerOne_cycle T)) := by
  let K := (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).cocomplex
  apply extClass_augmentation_lift (injectiveZeroQuotientSequence T)
    (injectiveZeroQuotient_shortExact T) (rationalConstantInjectiveComplex T)
    (TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ])
    (K.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv
    (injectiveQuotientIntegerOne T) (injectiveQuotientIntegerOne_cycle T)
  · simpa [TopCat.Sheaf.injectiveResolutionAugmentation,
      TopCat.Sheaf.ambientConstantInjectiveResolution, injectiveZeroQuotientSequence,
      ShortComplex.cokernelSequence, K, HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq] using
      (extendedAugmentation_component K
        (TopCat.Sheaf.ambientConstantInjectiveResolution T (AddCommGrpCat.of ℚ)).ι).symm
  · change (injectiveZeroQuotientSequence T).g ≫
      (injectiveZeroQuotientToOne T ≫
        (K.extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).inv) =
      (K.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv ≫
        (K.extend ComplexShape.embeddingUpNat).d 0 1
    rw [K.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, injectiveZeroQuotient_comp_one]

/-- Actual quotient-section extension classes retain the negative specified cocycle after source precomposition and the fixed coefficient augmentation.
Source: HodgeConjecture kInjectiveDerivedHomAddEquivCohomologyClass_precomp; Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem injectiveZeroQuotient_integer_extClass_precomp (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)]
    {P : TopCat.Sheaf AddCommGrpCat T} (t : P ⟶ (injectiveZeroQuotientSequence T).X₃) :
    kInjectiveDerivedHomAddEquivCohomologyClass
      ((CochainComplex.singleFunctor _ 0).obj P) (rationalConstantInjectiveComplex T) 1
      (((Abelian.Ext.mk₀.{0} t).comp (injectiveZeroQuotient_shortExact T).extClass
          (zero_add 1)).hom ≫
        (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map
          (TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ]))) =
    CohomologyClass.mk (-Cocycle.fromSingleMk (t ≫ injectiveQuotientIntegerOne T)
      (zero_add 1) 2 rfl
      (by rw [Category.assoc, injectiveQuotientIntegerOne_cycle, Limits.comp_zero])) := by
  rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  have ht : (DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat T) 0).map t =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map t) := by
    with_unfolding_all rfl
  rw [ht, Category.assoc, kInjectiveDerivedHomAddEquivCohomologyClass_precomp,
    injectiveZeroQuotient_integer_extClass, precompClass_mk]
  congr 1
  apply Cocycle.ext
  change (Cochain.ofHom ((CochainComplex.singleFunctor _ 0).map t)).comp
      (-Cochain.fromSingleMk (injectiveQuotientIntegerOne T) (zero_add 1)) (zero_add 1) =
    -Cochain.fromSingleMk (t ≫ injectiveQuotientIntegerOne T) (zero_add 1)
  rw [Cochain.comp_neg, ← Cochain.fromSingleMk_precomp]

#print axioms injectiveZeroQuotient_integer_extClass_precomp
#print axioms injectiveZeroQuotient_integer_extClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
