module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationIso
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives

/-- The actual sheafified form cutoff maps to the full integer-indexed holomorphic de Rham complex. -/
def filteredHolomorphicDeRhamSheafToFullInt
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) :
    filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p ⟶ Ω•(X) :=
  HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
      (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) p) ≫
        (holomorphicDeRhamSheafificationIso X (dim X.left)).hom) ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
