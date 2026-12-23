module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorFixedLeft

@[expose] public section

/-! # Original quotient representatives of actual fixed-left relative tensor chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- An absolute representative of a relative second-factor chain gives the
original fixed-left tensor chain in the original relative tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeTensorFixedLeft_projection_apply (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) (v : (rationalChains P.fst).X q) :
    (rightRelativeTensorFixedLeft X P p q c).hom
        (((relativeChainProjection ℚ P).f q).hom v) =
      ((cokernel.π (rightProductTensorInclusion X P)).f (p + q)).hom
        (tensorChainFixedLeft X P.fst p q c v) := by
  exact congrArg (fun k => k.hom v) (rightRelativeTensorFixedLeft_quotient X P p q c)

end HodgeLean.Foundations.Motives
