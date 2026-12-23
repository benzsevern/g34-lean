module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffIntegerInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerCutoffInclusionComponent
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffExtendInclusionComponent

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual natural-to-integer cutoff comparison is an isomorphism of complexes. -/
theorem naturalCochainCutoffIntegerComparison_isIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℕ) (p : ℕ) :
    IsIso (naturalCochainCutoffIntegerComparison K p) := by
  haveI : ∀ n, IsIso ((naturalCochainCutoffIntegerComparison K p).f n) := by
    intro n
    by_cases hn : n < (p : ℤ)
    · apply IsZero.isIso (naturalCochainCutoff_extend_isZero_X K p n hn)
      apply (K.extend ComplexShape.embeddingUpNat).isZero_stupidTrunc_X
      intro j hj
      change (p : ℤ) + (j : ℤ) = n at hj
      omega
    · letI := integerCochainCutoffInclusion_f_isIso
        (K.extend ComplexShape.embeddingUpNat) (p : ℤ) n (le_of_not_gt hn)
      letI := naturalCochainCutoffInclusion_extend_f_isIso K p n (le_of_not_gt hn)
      have he := congrArg (fun f => f.f n) (naturalCochainCutoffIntegerComparison_inclusion K p)
      change (naturalCochainCutoffIntegerComparison K p).f n ≫
          (HomologicalComplex.stupidTruncInclusion (K.extend ComplexShape.embeddingUpNat)
            (ComplexShape.embeddingUpIntGE (p : ℤ))).f n = _ at he
      haveI : IsIso ((naturalCochainCutoffIntegerComparison K p).f n ≫
          (HomologicalComplex.stupidTruncInclusion (K.extend ComplexShape.embeddingUpNat)
            (ComplexShape.embeddingUpIntGE (p : ℤ))).f n) := by rw [he]; infer_instance
      exact IsIso.of_isIso_comp_right ((naturalCochainCutoffIntegerComparison K p).f n)
        ((HomologicalComplex.stupidTruncInclusion (K.extend ComplexShape.embeddingUpNat)
          (ComplexShape.embeddingUpIntGE (p : ℤ))).f n)
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeLean.Foundations.Motives
