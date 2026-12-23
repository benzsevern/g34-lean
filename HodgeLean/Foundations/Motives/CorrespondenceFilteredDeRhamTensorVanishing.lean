module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorComplex
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamVanishing

@[expose] public section

/-! # Actual tensor degrees below the sum of two cutoffs
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual total tensor of two holomorphic cutoffs vanishes below their sum. -/
theorem filteredHolomorphicDeRhamTensorPresheafComplex_isZero_X
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (p q n : ℕ) (hn : n < p + q) :
    IsZero ((filteredHolomorphicDeRhamTensorPresheafComplex X d p q).X n) := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  let K₁ := filteredHolomorphicDeRhamPresheafComplex X d p
  let K₂ := filteredHolomorphicDeRhamPresheafComplex X d q
  let F := additiveTensorPresheafBifunctor C
  change IsZero ((HomologicalComplex.mapBifunctor K₁ K₂ F (ComplexShape.up ℕ)).X n)
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  have hij' : i + j = n := hij
  rw [Category.comp_id, comp_zero]
  by_cases hi : i < p
  · have hF := F.map_isZero
      (filteredHolomorphicDeRhamPresheafComplex_isZero_X X d p i hi)
    have hS : IsZero ((F.obj (K₁.X i)).obj (K₂.X j)) := by
      rw [IsZero.iff_id_eq_zero] at hF ⊢
      exact congrArg (fun f => f.app (K₂.X j)) hF
    exact hS.eq_of_src _ _
  · have hj : j < q := by omega
    have hS := (F.obj (K₁.X i)).map_isZero
      (filteredHolomorphicDeRhamPresheafComplex_isZero_X X d q j hj)
    exact hS.eq_of_src _ _

end HodgeLean.Foundations.Motives
