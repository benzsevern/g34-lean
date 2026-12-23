module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorInverse
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductInverse

@[expose] public section

/-! # The original relative Eilenberg--Zilber chain homotopy equivalence
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Actual tensor chains modulo the original subspace tensor chains are
homotopy equivalent to actual chains of the original relative product pair.
The two comparison maps are the original descended cross and Alexander--Whitney maps.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
def rightRelativeProductTensorHomotopyEquiv (X : TopCat.{0}) (P : TopPair.{0}) :
    HomotopyEquiv (rightRelativeTensorChains X P)
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)) where
  hom := rightRelativeProductComparison X P
  inv := rightRelativeAlexanderWhitney X P
  homotopyHomInvId := rightRelativeTensorComparisonHomotopy X P
  homotopyInvHomId := rightRelativeProductComparisonHomotopy X P

end HodgeLean.Foundations.Motives
