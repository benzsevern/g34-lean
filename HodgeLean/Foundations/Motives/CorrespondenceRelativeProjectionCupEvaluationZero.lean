module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupCycle
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossTensorEvaluationZero

@[expose] public section

/-! # Original projection cups evaluated on relative zero-input crosses
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual projection-cup coclass evaluates the original relative cross
by the product of its original factor evaluations.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem rightRelativeProjectionCupCycle_cross_zero_evaluation
    (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (φ : LinearMap.ker ((rationalChains X).sc (p + 1)).f.hom.dualMap)
    (ψ : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).f.hom.dualMap)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) ((p + 1) + 0)
      (relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) ((p + 1) + 0)
        (rightRelativeProjectionCupCycle X P (p + 1) 0 φ ψ))
      (rightRelativeCrossHomologyZero X P p hd c hc
        ((((relativeChainFunctor ℚ).obj P).sc 0).moduleCatHomologyClass v)) =
      φ.1 c * ψ.1 v.1 := by
  let K := rightRelativeTensorChains X P
  let n := (p + 1) + 0
  let θ := rightRelativeTensorScalarCycle X P (p + 1) 0 φ ψ
  let β := relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n
    (rightRelativeProjectionCupCycle X P (p + 1) 0 φ ψ)
  let z := fixedLeftRelativeTensorCycleZero X P p c hc v
  have hb := rightRelativeProductTensorCohomologyEquiv_symm_cycle X P n θ
  have hm : rightRelativeProductTensorCohomologyEquiv X P n β =
      (K.sc n).linearDual.moduleCatHomologyClass θ := by
    have h := congrArg (rightRelativeProductTensorCohomologyEquiv X P n) hb
    simpa only [LinearEquiv.apply_symm_apply, β, K, θ, n,
      rightRelativeProjectionCupCycle] using h.symm
  have he := rightRelativeCrossHomologyZero_evaluation_tensor X P p hd c hc β v
  have h₂ := congrArg
    (fun a => (K.sc n).linearDualHomologyEquiv a ((K.sc n).moduleCatHomologyClass z)) hm
  have h₃ := ShortComplex.linearDualHomologyEquiv_class_apply_class (K.sc n) θ z
  exact he.trans (h₂.trans (h₃.trans
    (rightRelativeTensorScalarCochain_fixedLeft X P (p + 1) 0 φ.1 ψ.1 c v.1)))

example := @rightRelativeProjectionCupCycle_cross_zero_evaluation

end HodgeLean.Foundations.Motives
