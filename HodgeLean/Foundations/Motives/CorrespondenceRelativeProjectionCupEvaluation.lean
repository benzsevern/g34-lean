module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupCycle
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossTensorEvaluation

@[expose] public section

/-! # Evaluation of the actual relative projection cup on the actual cross -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual projection-cup coclass evaluates the original relative cross
by the product of its original factor evaluations. -/
theorem rightRelativeProjectionCupCycle_cross_evaluation
    (X : TopCat.{0}) (P : TopPair.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (φ : LinearMap.ker ((rationalChains X).sc d).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc (q + 1)).f.hom.dualMap)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc (q + 1)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + (q + 1))
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) (d + (q + 1))
        (rightRelativeProjectionCupCycle X P d (q + 1) φ ψ))
      (rightRelativeCrossHomologyPositive X P d q hd hpos c hc
        ((((relativeChainFunctor ℚ).obj P).sc (q + 1)).moduleCatHomologyClass v)) =
      φ.1 c * ψ.1 v.1 := by
  let K := rightRelativeTensorChains X P
  let n := d + (q + 1)
  let θ := rightRelativeTensorScalarCycle X P d (q + 1) φ ψ
  let β := relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n
    (rightRelativeProjectionCupCycle X P d (q + 1) φ ψ)
  let z := fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v
  have hb := rightRelativeProductTensorCohomologyEquiv_symm_cycle X P n θ
  have hm : rightRelativeProductTensorCohomologyEquiv X P n β =
      (K.sc n).linearDual.moduleCatHomologyClass θ := by
    have h := congrArg (rightRelativeProductTensorCohomologyEquiv X P n) hb
    simpa only [LinearEquiv.apply_symm_apply, β, K, θ, n,
      rightRelativeProjectionCupCycle] using h.symm
  have he := rightRelativeCrossHomologyPositive_evaluation_tensor X P d q hd hpos c hc β v
  have h₂ := congrArg
    (fun a => (K.sc n).linearDualHomologyEquiv a ((K.sc n).moduleCatHomologyClass z)) hm
  have h₃ := ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc n) θ z
  exact he.trans (h₂.trans (h₃.trans
    (rightRelativeTensorScalarCochain_fixedLeft X P d (q + 1) φ.1 ψ.1 c v.1)))

end HodgeLean.Foundations.Motives
