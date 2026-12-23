module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossNaturality

@[expose] public section

/-! # Naturality of actual zero-dimensional relative cross products
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The terminal relative homology cross map retains the original map of pairs. -/
theorem rightRelativeCrossHomologyZero_naturality (X : TopCat.{0}) {P Q : TopPair.{0}}
    (f : P ⟶ Q) (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) (v : RelativeHomology ℚ P 0) :
    relativeHomologyMap ℚ ((p + 1) + 0) (rightProductPairMap X f)
        (rightRelativeCrossHomologyZero X P p hd c hc v) =
      rightRelativeCrossHomologyZero X Q p hd c hc (relativeHomologyMap ℚ 0 f v) := by
  let F := (relativeChainFunctor ℚ).map f
  let G := (relativeChainFunctor ℚ).map (rightProductPairMap X f)
  let Fq := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 0).map F
  let Gn := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) ((p + 1) + 0)).map G
  have h : ShortComplex.homologyMap
      (rightRelativeCrossShortComplexZero X P p hd c hc ≫ Gn) =
    ShortComplex.homologyMap (Fq ≫ rightRelativeCrossShortComplexZero X Q p hd c hc) := by
    apply AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂, rightRelativeCrossShortComplexZero_τ₂]
    exact ModuleCat.hom_ext (rightRelativeCrossChain_naturality X f (p + 1) 0 c)
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h v

end HodgeLean.Foundations.Motives
