module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorToZeroInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffToZeroMaps
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorToFullInt

@[expose] public section

/-! # Multiplication after maps to the zero cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Actual multiplication into the full de Rham complex is unchanged by mapping both cutoffs to zero. -/
theorem filteredHolomorphicDeRhamTensorToZero_product
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamTensorToZeroInt X (dim X.left) p q ≫
      filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0 =
    filteredHolomorphicDeRhamTensorSheafToFullInt X p q := by
  let S := additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))
  change HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap
        (S.map (filteredHolomorphicDeRhamTensorPresheafInclusion X (dim X.left) 0 0) ≫
          holomorphicDeRhamSheafificationProduct X (dim X.left)) ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap
      (S.map (filteredHolomorphicDeRhamTensorPresheafInclusion X (dim X.left) p q) ≫
        holomorphicDeRhamSheafificationProduct X (dim X.left)) ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp, ← Category.assoc, ← S.map_comp,
    filteredHolomorphicDeRhamTensorToZero_inclusion]

end HodgeLean.Foundations.Motives
