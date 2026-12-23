module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomologyZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyZero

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
theorem relativeHomologyProjection_absoluteCrossZero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : Homology ℚ P.fst 0) :
    (relativeHomologyProjection ℚ (rightProductPair X P) ((p + 1) + 0)).hom
        (absoluteCrossHomologyZero X P.fst p hd c hc v) =
      rightRelativeCrossHomologyZero X P p hd c hc
        ((relativeHomologyProjection ℚ P 0).hom v) := by
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) 0).map (relativeChainProjection ℚ P)
  let G := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) ((p + 1) + 0)).map
      (relativeChainProjection ℚ (rightProductPair X P))
  have h : ShortComplex.homologyMap
        (absoluteCrossShortComplexZero X P.fst p hd c hc ≫ G) =
      ShortComplex.homologyMap
        (F ≫ rightRelativeCrossShortComplexZero X P p hd c hc) := by
    apply AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂, absoluteCrossShortComplexZero_τ₂,
      rightRelativeCrossShortComplexZero_τ₂]
    exact (rightRelativeCrossChain_quotient X P (p + 1) 0 c).symm
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h v

end HodgeLean.Foundations.Motives
