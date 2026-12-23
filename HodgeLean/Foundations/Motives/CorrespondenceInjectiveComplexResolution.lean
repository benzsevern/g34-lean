module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolutionData

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Select an actual injective replacement from the verified existence theorem. -/
def nonnegativeInjectiveComplexResolution {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (K : CochainComplex C ℕ) : NonnegativeInjectiveComplexResolution K :=
  Classical.choice (show Nonempty (NonnegativeInjectiveComplexResolution K) from by
    obtain ⟨J, f, hf, hJ⟩ := exists_nonnegative_injective_resolution K
    exact ⟨⟨J, f, hJ, hf⟩⟩)

end HodgeLean.Foundations.Motives
