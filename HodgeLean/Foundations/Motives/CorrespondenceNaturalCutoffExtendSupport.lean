module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffExtendVanishing

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- The extended natural cutoff is strictly supported above the same integer bound. -/
instance naturalCochainCutoff_extend_isStrictlyGE {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    CochainComplex.IsStrictlyGE
      ((naturalCochainCutoff K p).extend ComplexShape.embeddingUpNat) (p : ℤ) where
  isZero n hn := naturalCochainCutoff_extend_isZero_X K p n
    ((ComplexShape.notMem_range_embeddingUpIntGE_iff (p : ℤ) n).mp hn)

end HodgeLean.Foundations.Motives
