module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual filtered tensor map to the selected injective replacements is a quasi-isomorphism. -/
theorem filteredHolomorphicDeRhamInjectiveTensorComparison_quasiIso
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparison X d p q) := by
  let R := filteredHolomorphicDeRhamInjectiveResolution X d p
  let S := filteredHolomorphicDeRhamInjectiveResolution X d q
  letI := R.injective
  letI := S.injective
  letI := R.quasiIso
  letI := S.quasiIso
  exact filteredHolomorphicDeRhamTensorComparison_quasiIso X d p q
    R.complex S.complex R.ι S.ι

end HodgeLean.Foundations.Motives
