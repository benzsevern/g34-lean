module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafificationIso
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafProduct

@[expose] public section

/-! # Actual filtered multiplication in the holomorphic sheaf complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Sheafification gives actual multiplication into the sum cutoff of the original sheaf complex. -/
def filteredHolomorphicDeRhamSheafComplexProduct (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (filteredHolomorphicDeRhamTensorPresheafComplex X d p q) ⟶
      naturalCochainCutoff (holomorphicDeRhamComplex X d) (p + q) :=
  (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
      (filteredHolomorphicDeRhamPresheafComplexProduct X d p q) ≫
    (filteredHolomorphicDeRhamSheafificationIso X d (p + q)).hom

end HodgeLean.Foundations.Motives
