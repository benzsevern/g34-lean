module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalIntersectionPair
public import Other.AlgebraicTopology.LocalHomology.PairExcision

@[expose] public section

/-! # Actual point-complement maps into intersecting normal supports
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Identity on the actual neighbourhood defines a map from its point
complement to the complement of intersecting normal supports.
Source: Hatcher, Algebraic Topology, §2.1, maps of relative pairs. -/
def pointNormalIntersectionPair (M : TopCat.{0}) (U : Set M) (x : M) (p q : ℕ)
    (f : C(U, Fin p → ℂ)) (g : C(U, Fin q → ℂ))
    (hzero : ∀ y : U, f y = 0 → g y = 0 → y.val = x) :
    neighborhoodPointComplementPair U x ⟶
      TopPair.ofSubset (X := TopCat.of U)
        ((ccm17_zeroSupport (TopCat.of U) p f ⊓
          ccm17_zeroSupport (TopCat.of U) q g : Closeds U) : Set U)ᶜ :=
  TopPair.ofSubsetHom (𝟙 (TopCat.of U)) (by
    intro y hy hz
    apply hy
    exact hzero y hz.1 hz.2)

example (M : TopCat.{0}) (U : Set M) (x : M) (p q : ℕ)
    (f : C(U, Fin p → ℂ)) (g : C(U, Fin q → ℂ))
    (hzero : ∀ y : U, f y = 0 → g y = 0 → y.val = x) (y : U) :
    (pointNormalIntersectionPair M U x p q f g hzero).hom.right y = y := rfl

end HodgeLean.Foundations.Motives
