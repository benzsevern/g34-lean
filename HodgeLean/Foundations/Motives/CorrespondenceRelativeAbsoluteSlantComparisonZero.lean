module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeAbsoluteCrossComparisonZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSlantZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantZero

@[expose] public section

/-! # Original relative slant agrees with actual absolute slant after support forgetting
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original support forgetting identifies actual relative slant with the actual
absolute slant on the original underlying product class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative slant products. -/
theorem rightRelativeSlantZero_toAbsolute (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) ((p + 1) + 0)) :
    relativeCohomologyToAbsolute ℚ P 0
        (rightRelativeSlantZero X P p hd c hc β) =
      absoluteSlantZero X P.fst p hd c hc
        (relativeCohomologyToAbsolute ℚ (rightProductPair X P) ((p + 1) + 0) β) := by
  apply (cohomologyEquivDualHomology ℚ P.fst 0).injective
  ext v
  simp only [cohomologyEquivDualHomology_relativeCohomologyToAbsolute,
    rightRelativeSlantZero_evaluation, absoluteSlantZero_evaluation]
  have he := cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ
    (rightProductPair X P) ((p + 1) + 0) β
    (absoluteCrossHomologyZero X P.fst p hd c hc v)
  have hx := congrArg
    (relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) ((p + 1) + 0) β)
    (relativeHomologyProjection_absoluteCrossZero X P p hd c hc v)
  exact (he.trans hx).symm

end HodgeLean.Foundations.Motives
