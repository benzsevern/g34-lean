module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossNaturality

@[expose] public section

/-! # Original relative homology cross products under actual maps of pairs
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual relative homology cross products retain their original maps of pairs.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossHomologyPositive_naturality (X : TopCat.{0}) {P Q : TopPair.{0}}
    (f : P ⟶ Q) (d q : ℕ) (hd : Even d) (hpos : 0 < d)
    (c : (rationalChains X).X d) (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (v : RelativeHomology ℚ P (q + 1)) :
    relativeHomologyMap ℚ (d + (q + 1)) (rightProductPairMap X f)
        (rightRelativeCrossHomologyPositive X P d q hd hpos c hc v) =
      rightRelativeCrossHomologyPositive X Q d q hd hpos c hc
        (relativeHomologyMap ℚ (q + 1) f v) := by
  let F := (relativeChainFunctor ℚ).map f
  let G := (relativeChainFunctor ℚ).map (rightProductPairMap X f)
  let Fq := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (q + 1)).map F
  let Gn := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (d + (q + 1))).map G
  have h : ShortComplex.homologyMap
        (rightRelativeCrossShortComplexPositive X P d q hd hpos c hc ≫ Gn) =
      ShortComplex.homologyMap
        (Fq ≫ rightRelativeCrossShortComplexPositive X Q d q hd hpos c hc) := by
    apply AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂, rightRelativeCrossShortComplexPositive_τ₂]
    exact ModuleCat.hom_ext (rightRelativeCrossChain_naturality X f d (q + 1) c)
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h v

end HodgeLean.Foundations.Motives
