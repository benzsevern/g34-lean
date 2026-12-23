module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceNaturality

@[expose] public section

/-! # Actual product pairs with the finite cohomology factor first
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives

/-- The actual product of the specified space with the specified pair.
Source: Hatcher, Algebraic Topology, §§2.1 and 3.2. -/
def firstFactorProductPair (X : TopCat.{0}) (P : TopPair.{0}) : TopPair.{0} :=
  TopPair.of (topologicalProductMap (𝟙 X) P.map)
    (Topology.IsEmbedding.id.prodMap P.isEmbedding_map)

example (X : TopCat.{0}) (P : TopPair.{0}) (x : X) (y : P.snd) :
    (firstFactorProductPair X P).map (x, y) = (x, P.map y) := rfl

end HodgeLean.Foundations.Motives
