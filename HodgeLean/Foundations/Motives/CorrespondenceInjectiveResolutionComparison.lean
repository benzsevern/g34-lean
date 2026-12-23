module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData
public import HodgeLean.Foundations.Motives.CorrespondenceNonnegativeInjectiveComparisonLift

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- An actual comparison map between two nonnegative injective replacements of the same complex. -/
def nonnegativeInjectiveComplexResolutionComparison
    {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℕ}
    (R S : NonnegativeInjectiveComplexResolution K) : R.complex ⟶ S.complex := by
  letI := R.quasiIso
  letI := S.injective
  exact Classical.choose (exists_nonnegative_KInjective_comparison_lift R.ι S.ι)

end HodgeLean.Foundations.Motives
