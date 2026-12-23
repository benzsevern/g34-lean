module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorInclusion

@[expose] public section

/-! # The total differential on actual form-degree summands
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The actual total tensor differential has the two usual signed factor terms. -/
theorem holomorphicDeRhamTensorInclusion_differential (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    holomorphicDeRhamTensorInclusion X d p q (p + q) rfl ≫
        (holomorphicDeRhamTensorPresheafComplex X d).d (p + q) (p + q + 1) =
      additiveTensorPresheafMap (holomorphicDeRhamDifferential X d p)
          (𝟙 (holomorphicDeRhamPresheaf X d q)) ≫
        holomorphicDeRhamTensorInclusion X d (p + 1) q (p + q + 1) (by omega) +
      ((-1 : ℤˣ) ^ p) •
        (additiveTensorPresheafMap (𝟙 (holomorphicDeRhamPresheaf X d p))
            (holomorphicDeRhamDifferential X d q) ≫
          holomorphicDeRhamTensorInclusion X d p (q + 1) (p + q + 1) (by omega)) := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  let K := holomorphicDeRhamPresheafComplex X d
  let F := additiveTensorPresheafBifunctor C
  change HomologicalComplex.ιMapBifunctor K K F (ComplexShape.up ℕ) p q (p + q) rfl ≫
    (HomologicalComplex.mapBifunctor K K F (ComplexShape.up ℕ)).d (p + q) (p + q + 1) = _
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K K F (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q (p + q + 1) (by dsimp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq K K F (ComplexShape.up ℕ)
      p (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl) (p + q + 1) (by dsimp; omega)]
  change (1 : ℤˣ) •
      ((F.map (K.d p (p + 1))).app (K.X q) ≫
        HomologicalComplex.ιMapBifunctor K K F (ComplexShape.up ℕ) (p + 1) q (p + q + 1) _) +
    ((-1 : ℤˣ) ^ p) •
      ((F.obj (K.X p)).map (K.d q (q + 1)) ≫
        HomologicalComplex.ιMapBifunctor K K F (ComplexShape.up ℕ) p (q + 1) (p + q + 1) _) = _
  rw [one_smul]
  simp only [K, holomorphicDeRhamPresheafComplex_d]
  rfl

end HodgeLean.Foundations.Motives
