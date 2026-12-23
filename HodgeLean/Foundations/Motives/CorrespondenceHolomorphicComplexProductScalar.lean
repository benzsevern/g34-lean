module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductScalar
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap

@[expose] public section

/-! # Complex scalars on the actual total holomorphic product
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The first-factor scalar map passes through total holomorphic multiplication. -/
theorem holomorphicDeRhamPresheafComplexProduct_scalar_left
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] (c : ℂ) :
    additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
        (holomorphicDeRhamPresheafComplexScalar X d c) (𝟙 _) ≫
      holomorphicDeRhamPresheafComplexProduct X d =
    holomorphicDeRhamPresheafComplexProduct X d ≫
      holomorphicDeRhamPresheafComplexScalar X d c := by
  let C := Opens (TopCat.of (ComplexPoint X))
  let K := holomorphicDeRhamPresheafComplex X d
  let F := additiveTensorPresheafBifunctor C
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  change HomologicalComplex.mapBifunctorMap
    (holomorphicDeRhamPresheafComplexScalar X d c) (𝟙 K) F (.up ℕ) ≫ _ = _
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := K) (K₂ := K) (F := F) (c := .up ℕ)
  intro p q h
  change HomologicalComplex.ιMapBifunctor K K F (.up ℕ) p q n h ≫
      ((HomologicalComplex.mapBifunctorMap (holomorphicDeRhamPresheafComplexScalar X d c)
        (𝟙 K) F (.up ℕ)).f n ≫ holomorphicDeRhamComplexProductComponent X d n) =
    holomorphicDeRhamTensorInclusion X d p q n h ≫
      (holomorphicDeRhamComplexProductComponent X d n ≫ scalarHolomorphicDeRhamPresheaf X d n c)
  rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorMap]
  simp only [Category.assoc]
  rw [← Category.assoc (holomorphicDeRhamTensorInclusion X d p q n h),
    holomorphicDeRhamComplexProductComponent_summand]
  change additiveTensorPresheafMap (scalarHolomorphicDeRhamPresheaf X d p c) (𝟙 _) ≫
      additiveTensorPresheafMap (𝟙 _) (𝟙 _) ≫
        holomorphicDeRhamTensorInclusion X d p q n h ≫ holomorphicDeRhamComplexProductComponent X d n = _
  rw [additiveTensorPresheafMap_id, Category.id_comp,
    holomorphicDeRhamComplexProductComponent_summand]
  exact holomorphicDeRhamPresheafProductOf_scalar_left X d h c

end HodgeLean.Foundations.Motives
