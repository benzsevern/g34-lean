module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeAbsoluteSlantComparisonZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantDegreeZero

@[expose] public section

/-! # Actual relative degree-zero slant in the original positive degree
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Actual relative degree-zero slant indexed by any original positive cycle degree.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
def rightRelativeSlantDegreeZero (X : TopCat.{0}) (P : TopPair.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    RelativeCohomology ℚ (rightProductPair X P) (d + 0) →ₗ[ℚ]
      RelativeCohomology ℚ P 0 := by
  cases d with
  | zero => omega
  | succ p => exact rightRelativeSlantZero X P p hd c (by simpa using hc)

/-- Relative degree-zero slant retains the actual absolute comparison at its original degree.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
theorem rightRelativeSlantDegreeZero_toAbsolute (X : TopCat.{0}) (P : TopPair.{0})
    (d : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) (d + 0)) :
    relativeCohomologyToAbsolute ℚ P 0
        (rightRelativeSlantDegreeZero X P d hd hpos c hc β) =
      absoluteSlantDegreeZero X P.fst d hd hpos c hc
        (relativeCohomologyToAbsolute ℚ (rightProductPair X P) (d + 0) β) := by
  cases d with
  | zero => omega
  | succ p =>
    exact rightRelativeSlantZero_toAbsolute X P p hd c (by simpa using hc) β

end HodgeLean.Foundations.Motives
