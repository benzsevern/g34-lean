module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamComplexProductSummand
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorInclusionDifferential

@[expose] public section

/-! # Multiplication commutes with the actual total tensor differential
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The degreewise multiplication maps respect the total tensor differential. -/
theorem holomorphicDeRhamComplexProductComponent_differential
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom] (n : ℕ) :
    (holomorphicDeRhamTensorPresheafComplex X d).d n (n + 1) ≫
        holomorphicDeRhamComplexProductComponent X d (n + 1) =
      holomorphicDeRhamComplexProductComponent X d n ≫ holomorphicDeRhamDifferential X d n := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := holomorphicDeRhamPresheafComplex X d)
    (K₂ := holomorphicDeRhamPresheafComplex X d)
    (F := additiveTensorPresheafBifunctor C) (c := ComplexShape.up ℕ)
  intro p q h
  have hpq : p + q = n := h
  subst n
  change holomorphicDeRhamTensorInclusion X d p q (p + q) rfl ≫
      ((holomorphicDeRhamTensorPresheafComplex X d).d (p + q) (p + q + 1) ≫
        holomorphicDeRhamComplexProductComponent X d (p + q + 1)) =
    holomorphicDeRhamTensorInclusion X d p q (p + q) rfl ≫
      (holomorphicDeRhamComplexProductComponent X d (p + q) ≫
        holomorphicDeRhamDifferential X d (p + q))
  rw [← Category.assoc, holomorphicDeRhamTensorInclusion_differential,
    Preadditive.add_comp, Linear.units_smul_comp]
  simp only [Category.assoc, holomorphicDeRhamComplexProductComponent_summand X d]
  conv_rhs =>
    rw [← Category.assoc,
      holomorphicDeRhamComplexProductComponent_summand X d p q (p + q) rfl]
  simpa only [add_comm] using (holomorphicDeRhamPresheafProduct_differential X d p q).symm

end HodgeLean.Foundations.Motives
