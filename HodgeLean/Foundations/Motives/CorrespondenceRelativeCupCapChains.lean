module

public import HodgeLean.Adapters.CycleClassDivisorProductDefs
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Triad

@[expose] public section

/-! # Evaluation of the original supported cup against actual relative cap
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On every actual ambient chain, the original supported cup lift evaluates
as the second relative cochain on the actual triad cap lift.
Source: Hatcher, Algebraic Topology, §3.3, the cup-cap evaluation identity. -/
theorem supported_cup_cap_lift_evaluation (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset (X := X) Tᶜ) q)
    (z : (SingularChainComplex ℚ X).X (p + q)) :
    ccm13_relativeCupLift X S T p q u v z =
      v (triadCapLift ℚ X Sᶜ Tᶜ p q u z) := rfl

#print axioms supported_cup_cap_lift_evaluation
end HodgeLean.Foundations.Motives
