module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorFixedLeft

@[expose] public section

/-! # Actual fixed-left relative singular cross chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Cross an actual first-factor chain with the original relative second-factor
chains, taking values in the original relative product pair.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
def rightRelativeCrossChain (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) :
    RelativeChainGroup ℚ P q ⟶ RelativeChainGroup ℚ (rightProductPair X P) (p + q) :=
  rightRelativeTensorFixedLeft X P p q c ≫ (rightRelativeProductComparison X P).f (p + q)

/-- Taking an original absolute representative commutes with the actual relative
cross-chain construction.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossChain_quotient (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) :
    (relativeChainProjection ℚ P).f q ≫ rightRelativeCrossChain X P p q c =
      ModuleCat.ofHom (tensorChainFixedLeft X P.fst p q c) ≫
        (tensorProductComparison X P.fst).f (p + q) ≫
        (relativeChainProjection ℚ (rightProductPair X P)).f (p + q) := by
  unfold rightRelativeCrossChain
  rw [← Category.assoc, rightRelativeTensorFixedLeft_quotient, Category.assoc,
    ← HomologicalComplex.comp_f, rightRelativeProductComparison_quotient,
    HomologicalComplex.comp_f]

/-- Evaluating an original relative cross chain on an actual quotient
representative gives the original absolute cross chain in the product quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossChain_projection_apply (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) (v : (rationalChains P.fst).X q) :
    (rightRelativeCrossChain X P p q c).hom
        (((relativeChainProjection ℚ P).f q).hom v) =
      ((relativeChainProjection ℚ (rightProductPair X P)).f (p + q)).hom
        (((tensorProductComparison X P.fst).f (p + q)).hom
          (tensorChainFixedLeft X P.fst p q c v)) := by
  exact congrArg (fun k => k.hom v) (rightRelativeCrossChain_quotient X P p q c)

end HodgeLean.Foundations.Motives
