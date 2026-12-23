module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorHomExt
public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafAugmentation
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafComplexProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSingularConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexInclusionNaturality

@[expose] public section

/-! # Multiplicativity of the actual singular presheaf augmentation
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual singular constant augmentation is multiplicative as a map of the original presheaf complexes. -/
theorem constantsToSingularCochainPresheafComplex_product (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheafComplexMap Y (constantsToSingularCochainPresheafComplex R Y)
        (constantsToSingularCochainPresheafComplex R Y) ≫ singularCochainPresheafComplexProduct R Y =
    constantPresheafComplexProduct R Y ≫ constantsToSingularCochainPresheafComplex R Y := by
  apply constantPresheafTensor_hom_ext Y (AddCommGrpCat.of R) (AddCommGrpCat.of R)
  simp only [HomologicalComplex.comp_f, singularCochainPresheafComplexProduct]
  rw [← Category.assoc, additiveTensorPresheafComplexInclusion_naturality,
    Category.assoc, singularCochainComplexProductComponent_summand R Y 0 0 0 rfl]
  rw [← Category.assoc, constantPresheafComplexProduct_summand]
  simp only [constantsToSingularCochainPresheafComplex,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact constantsToSingularCochainZero_product R Y

end HodgeLean.Foundations.Motives
