module

public import HodgeLean.Foundations.Library.Singular.ProductComparison
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

@[expose] public section

/-! # Actual relative tensor and product singular chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual pair `(X × Y, X × A)` for an original embedded pair `(Y,A)`.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightProductPair (X : TopCat.{0}) (P : TopPair.{0}) : TopPair.{0} :=
  TopPair.of (topologicalProductMap (𝟙 X) P.map)
    (Topology.IsEmbedding.id.prodMap (TopPair.isEmbedding_map P))

/-- The original subspace tensor-chain inclusion.
Source: Hatcher, Algebraic Topology, §3.2, relative tensor chains. -/
def rightProductTensorInclusion (X : TopCat.{0}) (P : TopPair.{0}) :
    rationalTensorChains X P.snd ⟶ rationalTensorChains X P.fst :=
  rationalTensorChainMap (𝟙 X) P.map

/-- The actual quotient of tensor chains by the original subspace tensor chains.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeTensorChains (X : TopCat.{0}) (P : TopPair.{0}) :
    ChainComplex (ModuleCat ℚ) ℕ :=
  cokernel (rightProductTensorInclusion X P)

end HodgeLean.Foundations.Motives
