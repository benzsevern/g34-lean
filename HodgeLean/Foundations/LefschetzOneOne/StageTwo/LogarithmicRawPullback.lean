module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawContinuousPullbackEvaluation

@[expose] public section

/-! Actual raw logarithmic cochains under arbitrary continuous pullback. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Pullback along an actual continuous subspace map retains the raw logarithmic cochain of the literal pulled-back punctured-plane function.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem logarithmicRawOneCochain_pullback (S T : TopCat.{0}) (U : Opens S) (V : Opens T)
    (f : C(U, V)) (u : C(V, {z : ℂ // z ≠ 0})) :
    (rawContinuousPullback S T U V f).f 1 (logarithmicRawOneCochain T V u) =
      logarithmicRawOneCochain S U (u.comp f) := by
  apply (singularCochainEquivSimplexFunction ℚ S (Opposite.op U) 1).injective
  funext σ
  change singularCochainToSimplexFunction ℚ S (Opposite.op U) 1
    ((rawContinuousPullback S T U V f).f 1 (logarithmicRawOneCochain T V u)) σ =
      singularCochainToSimplexFunction ℚ S (Opposite.op U) 1
        (logarithmicRawOneCochain S U (u.comp f)) σ
  rw [rawContinuousPullback_eval]
  erw [logarithmicRawOneCochain_eval, logarithmicRawOneCochain_eval]
  apply congrArg rationalLogIncrement
  ext t
  rfl

#print axioms logarithmicRawOneCochain_pullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
