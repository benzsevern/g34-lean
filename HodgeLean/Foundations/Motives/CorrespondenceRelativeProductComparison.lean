module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductChains

@[expose] public section

/-! # The actual tensor-to-product comparison on original relative chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original tensor-to-product comparison vanishes on the actual subspace
chains after passage to the original relative product chains.
Source: Hatcher, Algebraic Topology, §3.2, naturality of the cross product. -/
theorem rightProductTensorInclusion_comparison_zero (X : TopCat.{0}) (P : TopPair.{0}) :
    rightProductTensorInclusion X P ≫ tensorProductComparison X P.fst ≫
      relativeChainProjection ℚ (rightProductPair X P) = 0 := by
  rw [← Category.assoc]
  change (rationalTensorChainMap (𝟙 X) P.map ≫ tensorProductComparison X P.fst) ≫ _ = 0
  rw [tensorProductComparison_naturality, Category.assoc]
  have h := cokernel.condition ((chainPairFunctor ℚ).obj (rightProductPair X P)).hom
  change rationalChainMap (topologicalProductMap (𝟙 X) P.map) ≫
    relativeChainProjection ℚ (rightProductPair X P) = 0 at h
  rw [h, comp_zero]

/-- The original cross-product chain comparison descends to the actual relative
quotients, with no choice of relative representatives.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeProductComparison (X : TopCat.{0}) (P : TopPair.{0}) :
    rightRelativeTensorChains X P ⟶ (relativeChainFunctor ℚ).obj (rightProductPair X P) :=
  cokernel.desc (rightProductTensorInclusion X P)
    (tensorProductComparison X P.fst ≫ relativeChainProjection ℚ (rightProductPair X P))
    (rightProductTensorInclusion_comparison_zero X P)

/-- The actual descended cross product retains its original quotient square.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeProductComparison_quotient (X : TopCat.{0}) (P : TopPair.{0}) :
    cokernel.π (rightProductTensorInclusion X P) ≫ rightRelativeProductComparison X P =
      tensorProductComparison X P.fst ≫ relativeChainProjection ℚ (rightProductPair X P) :=
  cokernel.π_desc _ _ _

end HodgeLean.Foundations.Motives
