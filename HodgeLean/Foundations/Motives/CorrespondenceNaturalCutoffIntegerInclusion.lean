module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffIntegerComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedTruncationLiftInclusion

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- The actual natural-to-integer cutoff comparison recovers the extended cutoff inclusion. -/
theorem naturalCochainCutoffIntegerComparison_inclusion {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    naturalCochainCutoffIntegerComparison K p ≫
      HomologicalComplex.stupidTruncInclusion (K.extend ComplexShape.embeddingUpNat)
        (ComplexShape.embeddingUpIntGE (p : ℤ)) =
    HomologicalComplex.extendMap (naturalCochainCutoffInclusion K p) ComplexShape.embeddingUpNat :=
  supportedStupidTruncLift_inclusion _ _ _ _

end HodgeLean.Foundations.Motives
