module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeAbsoluteCrossComparison
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSlantCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantCohomology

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
theorem rightRelativeSlantPositive_toAbsolute (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) (d + (q + 1))) :
    relativeCohomologyToAbsolute ℚ P (q + 1)
        (rightRelativeSlantPositive X P d q hd hpos c hc β) =
      absoluteSlantPositive X P.fst d q hd hpos c hc
        (relativeCohomologyToAbsolute ℚ (rightProductPair X P) (d + (q + 1)) β) := by
  apply (cohomologyEquivDualHomology ℚ P.fst (q + 1)).injective
  ext v
  simp only [cohomologyEquivDualHomology_relativeCohomologyToAbsolute,
    rightRelativeSlantPositive_evaluation, absoluteSlantPositive_evaluation]
  have he := cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ
    (rightProductPair X P) (d + (q + 1)) β
    (absoluteCrossHomologyPositive X P.fst d q hd hpos c hc v)
  have hx := congrArg
    (relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + (q + 1)) β)
    (relativeHomologyProjection_absoluteCross X P d q hd hpos c hc v)
  exact (he.trans hx).symm

end HodgeLean.Foundations.Motives
