module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The selected actual global cocycle represents the image of its filtered hypercohomology class. -/
theorem filteredHolomorphicDeRhamInjectiveGlobalCycle_represents
    (X : Over (Spec ↧ℂ)) (d p n : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p)) :
    globalSectionsToHypercohomology X (filteredHolomorphicDeRhamInjectiveComplexInt X d p) (n : ℤ)
      ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
        (filteredHolomorphicDeRhamInjectiveComplexInt X d p)).homologyπ (n : ℤ)
          (filteredHolomorphicDeRhamInjectiveGlobalCycle X d p n α)) =
    hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d p) (n : ℤ) α := by
  letI := filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d p
  exact Classical.choose_spec (exists_globalSections_cycle_of_isKInjective X
    (filteredHolomorphicDeRhamInjectiveComplexInt X d p) (n : ℤ)
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d p) (n : ℤ) α))

end HodgeLean.Foundations.Motives
