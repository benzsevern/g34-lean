module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffZeroInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafToFullInt

@[expose] public section

/-! # The actual zero cutoff identifies with the full de Rham complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual sheafified zero cutoff maps isomorphically to the full integer de Rham complex. -/
theorem filteredHolomorphicDeRhamSheafToFullInt_zero_isIso
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] :
    IsIso (filteredHolomorphicDeRhamSheafToFullInt X 0) := by
  letI := naturalCochainCutoffInclusion_zero_isIso
    (holomorphicDeRhamPresheafComplex X (dim X.left))
  let S := additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))
  let f := S.map
    (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) 0) ≫
      (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
  change IsIso ((ComplexShape.embeddingUpNat.extendFunctor (AnalyticAdditiveSheaf X)).map f)
  infer_instance

end HodgeLean.Foundations.Motives
