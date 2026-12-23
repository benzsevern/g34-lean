module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientProduct
public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorHomExt
public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexInclusionNaturality

@[expose] public section

/-! # Multiplicativity of actual constant coefficient maps on complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual constant coefficient maps preserve multiplication on the original degree-zero complexes. -/
theorem constantAdditivePresheafComplexMap_product {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (Y : TopCat.{0}) :
    additiveTensorPresheafComplexMap Y (constantAdditivePresheafComplexMap φ Y)
        (constantAdditivePresheafComplexMap φ Y) ≫ constantPresheafComplexProduct S Y =
    constantPresheafComplexProduct R Y ≫ constantAdditivePresheafComplexMap φ Y := by
  apply constantPresheafTensor_hom_ext Y (AddCommGrpCat.of R) (AddCommGrpCat.of R)
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, additiveTensorPresheafComplexInclusion_naturality,
    Category.assoc, constantPresheafComplexProduct_summand S Y]
  rw [← Category.assoc, constantPresheafComplexProduct_summand R Y]
  rw [constantAdditivePresheafComplexMap_zero]
  exact constantAdditivePresheafMap_product φ Y

end HodgeLean.Foundations.Motives
