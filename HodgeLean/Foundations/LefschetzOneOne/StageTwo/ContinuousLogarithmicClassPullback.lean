module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawPullback
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Pullback along any actual continuous subspace map retains the specified logarithmic cycle of the pulled-back coordinate.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneCochain_pullback. -/
theorem logarithmicRawOneCycle_continuous_pullback (S T : TopCat.{0})
    (U : Opens S) (V : Opens T) (f : C(U, V)) (u : C(V, {z : ℂ // z ≠ 0})) :
    HomologicalComplex.cyclesMap (rawContinuousPullback S T U V f) 1
      (logarithmicRawOneCycle T V u) = logarithmicRawOneCycle S U (u.comp f) := by
  let K := openRawSingularCochainComplex ℚ S U
  apply (AddCommGrpCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (rawContinuousPullback S T U V f) 1)
    (logarithmicRawOneCycle T V u)
  change K.iCycles 1 (HomologicalComplex.cyclesMap (rawContinuousPullback S T U V f) 1
    (logarithmicRawOneCycle T V u)) =
    (rawContinuousPullback S T U V f).f 1
      ((openRawSingularCochainComplex ℚ T V).iCycles 1 (logarithmicRawOneCycle T V u)) at h
  rw [h, logarithmicRawOneCycle_ι, logarithmicRawOneCycle_ι]
  exact logarithmicRawOneCochain_pullback S T U V f u

/-- Actual raw logarithmic cohomology is natural under every actual continuous subspace map.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneCycle_continuous_pullback. -/
theorem logarithmicRawOneClass_continuous_pullback (S T : TopCat.{0})
    (U : Opens S) (V : Opens T) (f : C(U, V)) (u : C(V, {z : ℂ // z ≠ 0})) :
    HomologicalComplex.homologyMap (rawContinuousPullback S T U V f) 1
      (logarithmicRawOneClass T V u) = logarithmicRawOneClass S U (u.comp f) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (rawContinuousPullback S T U V f) 1)
    (logarithmicRawOneCycle T V u)
  change HomologicalComplex.homologyMap (rawContinuousPullback S T U V f) 1
      (logarithmicRawOneClass T V u) =
    (openRawSingularCochainComplex ℚ S U).homologyπ 1
      (HomologicalComplex.cyclesMap (rawContinuousPullback S T U V f) 1
        (logarithmicRawOneCycle T V u)) at h
  rw [logarithmicRawOneCycle_continuous_pullback] at h
  exact h

#print axioms logarithmicRawOneClass_continuous_pullback
#print axioms logarithmicRawOneCycle_continuous_pullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
