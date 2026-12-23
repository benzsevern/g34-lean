module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossEvenBoundary

@[expose] public section

/-! # Actual relative cross products on the original homology short complexes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual cross chains with an original even-degree cycle form a morphism
of the original relative homology short complexes in every positive degree.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeCrossShortComplexSucc (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    ((relativeChainFunctor ℚ).obj P).sc' ((q + 1) + 1) (q + 1) q ⟶
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc'
        (d + ((q + 1) + 1)) (d + (q + 1)) (d + q) where
  τ₁ := rightRelativeCrossChain X P d ((q + 1) + 1) c
  τ₂ := rightRelativeCrossChain X P d (q + 1) c
  τ₃ := rightRelativeCrossChain X P d q c
  comm₁₂ := ModuleCat.hom_ext (rightRelativeCrossChain_boundary_even X P d (q + 1) hd hpos c hc)
  comm₂₃ := ModuleCat.hom_ext (rightRelativeCrossChain_boundary_even X P d q hd hpos c hc)

end HodgeLean.Foundations.Motives
