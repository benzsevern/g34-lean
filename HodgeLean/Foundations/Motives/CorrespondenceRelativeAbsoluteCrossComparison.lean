module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomology
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology

@[expose] public section

/-! # Actual absolute cross products retain the original relative projection
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Projection of the actual absolute cross product is the original relative
cross product of the actual projected second-factor class.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem relativeHomologyProjection_absoluteCross (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : Homology ℚ P.fst (q + 1)) :
    (relativeHomologyProjection ℚ (rightProductPair X P) (d + (q + 1))).hom
        (absoluteCrossHomologyPositive X P.fst d q hd hpos c hc v) =
      rightRelativeCrossHomologyPositive X P d q hd hpos c hc
        ((relativeHomologyProjection ℚ P (q + 1)).hom v) := by
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (q + 1)).map (relativeChainProjection ℚ P)
  let G := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (d + (q + 1))).map
      (relativeChainProjection ℚ (rightProductPair X P))
  have h : ShortComplex.homologyMap
        (absoluteCrossShortComplexPositive X P.fst d q hd hpos c hc ≫ G) =
      ShortComplex.homologyMap
        (F ≫ rightRelativeCrossShortComplexPositive X P d q hd hpos c hc) := by
    apply AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂, absoluteCrossShortComplexPositive_τ₂,
      rightRelativeCrossShortComplexPositive_τ₂]
    exact (rightRelativeCrossChain_quotient X P d (q + 1) c).symm
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h v

end HodgeLean.Foundations.Motives
