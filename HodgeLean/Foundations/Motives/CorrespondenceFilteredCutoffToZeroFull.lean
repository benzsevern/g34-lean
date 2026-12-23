module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredCutoffToZeroMaps
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffToZeroInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafToFullInt

@[expose] public section

/-! # Actual cutoff maps to zero preserve their full-complex images
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Including a cutoff through its zero cutoff gives its original map to the full complex. -/
theorem filteredHolomorphicDeRhamCutoffToZero_full
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) :
    filteredHolomorphicDeRhamCutoffToZeroInt X (dim X.left) p ≫
      filteredHolomorphicDeRhamSheafToFullInt X 0 = filteredHolomorphicDeRhamSheafToFullInt X p := by
  let S := additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))
  change HomologicalComplex.extendMap _ ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap
        (S.map (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) 0) ≫
          (holomorphicDeRhamSheafificationIso X (dim X.left)).hom) ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap
      (S.map (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) p) ≫
        (holomorphicDeRhamSheafificationIso X (dim X.left)).hom) ComplexShape.embeddingUpNat
  rw [← HomologicalComplex.extendMap_comp, ← Category.assoc, ← S.map_comp,
    naturalCochainCutoffToZero_inclusion]

end HodgeLean.Foundations.Motives
