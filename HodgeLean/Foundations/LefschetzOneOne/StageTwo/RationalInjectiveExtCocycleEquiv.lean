module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.InjectiveQuotientIntegerExtClass

@[expose] public section

/-! The fixed rational coefficient augmentation as an explicit Ext cocycle equivalence. -/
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

/-- The actual fixed rational coefficient augmentation identifies Ext classes with classes of injective cochains.
Source: Weibel, An Introduction to Homological Algebra, §3.4; HodgeConjecture kInjectiveDerivedHomAddEquivCohomologyClass. -/
def rationalInjectiveExtCocycleEquiv (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)] (P : TopCat.Sheaf AddCommGrpCat T) (n : ℕ) :
    Abelian.Ext.{0} P 𝓒[T; AddCommGrpCat.of ℚ] n ≃+
      CohomologyClass ((CochainComplex.singleFunctor _ 0).obj P)
        (rationalConstantInjectiveComplex T) (n : ℤ) :=
  let ι := TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ]
  haveI : IsIso (DerivedCategory.Q.map ι) := inferInstance
  Abelian.Ext.homAddEquiv.trans <|
    (isoHomCongrAddEquiv (Iso.refl _)
      ((CategoryTheory.shiftFunctor _ (n : ℤ)).mapIso (asIso (DerivedCategory.Q.map ι)))).trans
      (kInjectiveDerivedHomAddEquivCohomologyClass _ (rationalConstantInjectiveComplex T) (n : ℤ))

/-- The fixed coefficient equivalence evaluates actual quotient-section extensions as negative specified quotient cocycles.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Mathlib isoHomCongrAddEquiv_apply. -/
theorem rationalInjectiveExtCocycleEquiv_quotient (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)]
    {P : TopCat.Sheaf AddCommGrpCat T} (t : P ⟶ (injectiveZeroQuotientSequence T).X₃) :
    rationalInjectiveExtCocycleEquiv T P 1
      ((Abelian.Ext.mk₀.{0} t).comp (injectiveZeroQuotient_shortExact T).extClass (zero_add 1)) =
    CohomologyClass.mk (-Cocycle.fromSingleMk (t ≫ injectiveQuotientIntegerOne T)
      (zero_add 1) 2 rfl
      (by rw [Category.assoc, injectiveQuotientIntegerOne_cycle, Limits.comp_zero])) := by
  let e := (Abelian.Ext.mk₀.{0} t).comp
    (injectiveZeroQuotient_shortExact T).extClass (zero_add 1)
  let ι := TopCat.Sheaf.injectiveResolutionAugmentation T 𝓒[T; AddCommGrpCat.of ℚ]
  have h1 : (isoHomCongrAddEquiv (Iso.refl _)
      ((CategoryTheory.shiftFunctor (DerivedCategory _) (1 : ℤ)).mapIso
        (asIso (DerivedCategory.Q.map ι)))) e.hom =
      e.hom ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map ι) := by
    rw [isoHomCongrAddEquiv_apply, Iso.refl_inv, Category.id_comp,
      Functor.mapIso_hom, asIso_hom]
  dsimp only [rationalInjectiveExtCocycleEquiv, AddEquiv.trans_apply]
  rw [Abelian.Ext.homAddEquiv_apply]
  erw [h1]
  exact injectiveZeroQuotient_integer_extClass_precomp T t

#print axioms rationalInjectiveExtCocycleEquiv_quotient
#print axioms rationalInjectiveExtCocycleEquiv
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
