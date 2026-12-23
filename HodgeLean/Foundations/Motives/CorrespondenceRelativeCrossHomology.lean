module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossShortComplex

@[expose] public section

/-! # Actual relative homology cross products with original even cycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual relative cross product as a morphism of the original short complexes.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeCrossShortComplexPositive (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    ((relativeChainFunctor ℚ).obj P).sc (q + 1) ⟶
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc (d + (q + 1)) :=
  let K := (relativeChainFunctor ℚ).obj P
  let L := (relativeChainFunctor ℚ).obj (rightProductPair X P)
  (K.isoSc' ((q + 1) + 1) (q + 1) q
      (by rw [ChainComplex.prev]) (ChainComplex.next_nat_succ q)).hom ≫
    rightRelativeCrossShortComplexSucc X P d q hd hpos c hc ≫
    (L.isoSc' (d + ((q + 1) + 1)) (d + (q + 1)) (d + q)
      (by rw [ChainComplex.prev]; omega)
      (by rw [show d + (q + 1) = (d + q) + 1 by omega,
        ChainComplex.next_nat_succ])).inv

/-- The actual short-complex comparison retains the original middle cross map.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossShortComplexPositive_τ₂ (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    (rightRelativeCrossShortComplexPositive X P d q hd hpos c hc).τ₂ =
      rightRelativeCrossChain X P d (q + 1) c := by
  simp [rightRelativeCrossShortComplexPositive, rightRelativeCrossShortComplexSucc] <;> cat_disch

/-- Cross an original positive relative homology class with a specified actual
even-degree singular cycle, in the original relative product pair.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeCrossHomologyPositive (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    RelativeHomology ℚ P (q + 1) →ₗ[ℚ]
      RelativeHomology ℚ (rightProductPair X P) (d + (q + 1)) :=
  (ShortComplex.homologyMap (rightRelativeCrossShortComplexPositive X P d q hd hpos c hc)).hom

end HodgeLean.Foundations.Motives
