module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensor the selected actual cocycles representing two filtered classes in their injective replacements. -/
def filteredHolomorphicDeRhamInjectiveTensorGlobalCycle
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q)).cycles
        ((n + m : ℕ) : ℤ) :=
  additiveSheafTensorGlobalCycle (TopCat.of (ComplexPoint X))
    (filteredHolomorphicDeRhamInjectiveResolution X d p).complex
    (filteredHolomorphicDeRhamInjectiveResolution X d q).complex n m
    (filteredHolomorphicDeRhamInjectiveGlobalCycle X d p n α)
    (filteredHolomorphicDeRhamInjectiveGlobalCycle X d q m β)

end HodgeLean.Foundations.Motives
