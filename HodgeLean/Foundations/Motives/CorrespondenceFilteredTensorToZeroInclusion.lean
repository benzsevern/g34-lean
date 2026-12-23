module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorInclusionMap
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffToZeroInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMapComposition

@[expose] public section

/-! # Tensor cutoff maps preserve inclusion into the full tensor
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Mapping both factors to their zero cutoff preserves the actual inclusion into the full tensor. -/
theorem filteredHolomorphicDeRhamTensorToZero_inclusion
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
        (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) p)
        (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) q) ≫
      filteredHolomorphicDeRhamTensorPresheafInclusion X d 0 0 =
    filteredHolomorphicDeRhamTensorPresheafInclusion X d p q := by
  rw [filteredHolomorphicDeRhamTensorPresheafInclusion_eq_tensorMap,
    filteredHolomorphicDeRhamTensorPresheafInclusion_eq_tensorMap,
    additiveTensorPresheafComplexMap_comp,
    naturalCochainCutoffToZero_inclusion, naturalCochainCutoffToZero_inclusion]

end HodgeLean.Foundations.Motives
