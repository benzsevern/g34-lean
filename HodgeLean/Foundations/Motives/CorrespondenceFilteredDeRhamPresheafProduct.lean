module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffLiftInclusion

@[expose] public section

/-! # Actual multiplication of holomorphic cochain cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Actual multiplication of two holomorphic cutoffs lands in the sum of their cutoff degrees. -/
def filteredHolomorphicDeRhamPresheafComplexProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    filteredHolomorphicDeRhamTensorPresheafComplex X d p q ⟶
      filteredHolomorphicDeRhamPresheafComplex X d (p + q) :=
  naturalCochainCutoffLift (filteredHolomorphicDeRhamTensorPresheafComplex X d p q)
    (holomorphicDeRhamPresheafComplex X d) (p + q)
    (fun i hi => filteredHolomorphicDeRhamTensorPresheafComplex_isZero_X X d p q i hi)
    (filteredHolomorphicDeRhamTensorPresheafInclusion X d p q ≫
      holomorphicDeRhamPresheafComplexProduct X d)

end HodgeLean.Foundations.Motives
