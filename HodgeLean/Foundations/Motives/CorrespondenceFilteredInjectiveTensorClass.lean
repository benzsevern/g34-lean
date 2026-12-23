module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual resolution-tensor hypercohomology class of the selected tensor cocycle. -/
def filteredHolomorphicDeRhamInjectiveTensorClass
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    ℍ^((n + m : ℕ) : ℤ)(X; filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q) :=
  globalSectionsToHypercohomology X (filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q)
    ((n + m : ℕ) : ℤ)
    ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q)).homologyπ
        ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamInjectiveTensorGlobalCycle X d p q n m α β))

end HodgeLean.Foundations.Motives
