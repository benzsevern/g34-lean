module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap

@[expose] public section

/-! # Tensor maps for the actual cutoff inclusions
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual filtered tensor inclusion is the tensor map of the actual factor inclusions. -/
theorem filteredHolomorphicDeRhamTensorPresheafInclusion_eq_tensorMap
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    filteredHolomorphicDeRhamTensorPresheafInclusion X d p q =
      additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
        (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X d) p)
        (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X d) q) := rfl

end HodgeLean.Foundations.Motives
