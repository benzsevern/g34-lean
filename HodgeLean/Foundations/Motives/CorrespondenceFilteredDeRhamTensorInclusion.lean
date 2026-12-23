module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorComplex

@[expose] public section

/-! # Inclusion of actual tensor cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Tensoring the actual cutoff inclusions maps the filtered tensor complex into the full tensor. -/
def filteredHolomorphicDeRhamTensorPresheafInclusion (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamTensorPresheafComplex X d p q ⟶
      holomorphicDeRhamTensorPresheafComplex X d := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  let e₁ : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  let e₂ : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) q
  letI : e₁.IsTruncGE := deRhamUpNatCutoffIsTruncGE p
  letI : e₂.IsTruncGE := deRhamUpNatCutoffIsTruncGE q
  exact HomologicalComplex.mapBifunctorMap
    (HomologicalComplex.stupidTruncInclusion (holomorphicDeRhamPresheafComplex X d) e₁)
    (HomologicalComplex.stupidTruncInclusion (holomorphicDeRhamPresheafComplex X d) e₂)
    (additiveTensorPresheafBifunctor C) (ComplexShape.up ℕ)

end HodgeLean.Foundations.Motives
