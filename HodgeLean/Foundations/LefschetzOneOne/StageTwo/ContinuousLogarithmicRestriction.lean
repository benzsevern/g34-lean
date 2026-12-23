module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ContinuousLogarithmicClassPullback

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Continuous raw pullback along an actual open inclusion is the specified raw restriction map.
Source: Bredon, Sheaf Theory, III.1; HodgeConjecture openRawSingularRestriction. -/
theorem rawContinuousPullback_open_inclusion (T : TopCat.{0}) {U V : Opens T} (i : U ⟶ V) :
    rawContinuousPullback T T U V ((Opens.toTopCat T).map i).hom =
      openRawSingularRestriction ℚ T i := by
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

/-- The actual raw logarithmic class of any nonzero continuous function restricts to the class of its literal restricted function.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneClass_continuous_pullback. -/
theorem logarithmicRawOneClass_continuous_restrict (T : TopCat.{0}) {U V : Opens T}
    (i : U ⟶ V) (a : C(V, {z : ℂ // z ≠ 0})) :
    HomologicalComplex.homologyMap (openRawSingularRestriction ℚ T i) 1
      (logarithmicRawOneClass T V a) =
      logarithmicRawOneClass T U (a.comp ((Opens.toTopCat T).map i).hom) := by
  rw [← rawContinuousPullback_open_inclusion]
  exact logarithmicRawOneClass_continuous_pullback T T U V ((Opens.toTopCat T).map i).hom a

#print axioms rawContinuousPullback_open_inclusion
#print axioms logarithmicRawOneClass_continuous_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
