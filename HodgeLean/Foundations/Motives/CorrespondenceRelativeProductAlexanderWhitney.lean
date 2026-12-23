module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductComparison
public import HodgeLean.Foundations.Library.Singular.ProductAWComparison

@[expose] public section

/-! # The actual Alexander--Whitney comparison on original relative chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original Alexander--Whitney comparison sends the actual subspace
product chains into the original subspace tensor chains.
Source: Hatcher, Algebraic Topology, §3.2, naturality of Alexander--Whitney. -/
theorem rightProductPair_AlexanderWhitney_zero (X : TopCat.{0}) (P : TopPair.{0}) :
    ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom ≫
      productAlexanderWhitney X P.fst ≫ cokernel.π (rightProductTensorInclusion X P) = 0 := by
  rw [← Category.assoc]
  change (rationalChainMap (topologicalProductMap (𝟙 X) P.map) ≫
    productAlexanderWhitney X P.fst) ≫ _ = 0
  rw [productAlexanderWhitney_naturality, Category.assoc]
  change productAlexanderWhitney X P.snd ≫
    (rightProductTensorInclusion X P ≫ cokernel.π (rightProductTensorInclusion X P)) = 0
  rw [cokernel.condition, comp_zero]

/-- Alexander--Whitney descends through the original relative product quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber maps. -/
def rightRelativeAlexanderWhitney (X : TopCat.{0}) (P : TopPair.{0}) :
    (relativeChainFunctor ℚ).obj (rightProductPair X P) ⟶ rightRelativeTensorChains X P :=
  cokernel.desc ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom
    (productAlexanderWhitney X P.fst ≫ cokernel.π (rightProductTensorInclusion X P))
    (rightProductPair_AlexanderWhitney_zero X P)

/-- The original relative Alexander--Whitney map retains its quotient square.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber maps. -/
theorem rightRelativeAlexanderWhitney_quotient (X : TopCat.{0}) (P : TopPair.{0}) :
    relativeChainProjection ℚ (rightProductPair X P) ≫ rightRelativeAlexanderWhitney X P =
      productAlexanderWhitney X P.fst ≫ cokernel.π (rightProductTensorInclusion X P) :=
  cokernel.π_desc _ _ _

end HodgeLean.Foundations.Motives
