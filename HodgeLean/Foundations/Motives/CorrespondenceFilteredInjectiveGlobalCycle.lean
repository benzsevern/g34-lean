module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveKInjective
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveReplacementInt
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Select an actual global cocycle representing the image of a filtered class in its injective replacement. -/
def filteredHolomorphicDeRhamInjectiveGlobalCycle
    (X : Over (Spec ↧ℂ)) (d p n : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p)) :
    (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (filteredHolomorphicDeRhamInjectiveComplexInt X d p)).cycles (n : ℤ) := by
  letI := filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d p
  exact Classical.choose (exists_globalSections_cycle_of_isKInjective X
    (filteredHolomorphicDeRhamInjectiveComplexInt X d p) (n : ℤ)
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d p) (n : ℤ) α))

end HodgeLean.Foundations.Motives
