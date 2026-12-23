module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffExtendSupport
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedTruncationLift

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The extended actual natural cutoff maps to the literal integer cutoff of the extended complex. -/
def naturalCochainCutoffIntegerComparison {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    (naturalCochainCutoff K p).extend ComplexShape.embeddingUpNat ⟶
    (K.extend ComplexShape.embeddingUpNat).stupidTrunc
      (ComplexShape.embeddingUpIntGE (p : ℤ)) :=
  supportedStupidTruncLift ((naturalCochainCutoff K p).extend ComplexShape.embeddingUpNat)
    (K.extend ComplexShape.embeddingUpNat) (ComplexShape.embeddingUpIntGE (p : ℤ))
    (HomologicalComplex.extendMap (naturalCochainCutoffInclusion K p) ComplexShape.embeddingUpNat)

end HodgeLean.Foundations.Motives
