module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCupComparison
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProjectionCupEvaluation

@[expose] public section

/-! # Original supported external cups evaluated on actual relative cross classes -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The supported external cup evaluates the actual support-restricted cross
by the original factor evaluations, with its scalar and support map retained. -/
theorem relativeExternalCup_cross_evaluation
    (X Y : TopCat.{0}) (S : Closeds X) (T : Closeds Y) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (α : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)).sc d).f.hom.dualMap)
    (β : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (q + 1)).f.hom.dualMap)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (q + 1)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ _ (d + (q + 1))
      (relativeExternalCup X Y S T d (q + 1)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) d α)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) (q + 1) β))
      (relativeHomologyMap ℚ (d + (q + 1)) (relativeExternalSupportPair X Y S T)
        (rightRelativeCrossHomologyPositive X (TopPair.ofSubset (T : Set Y)ᶜ) d q hd hpos c hc
          ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (q + 1)).moduleCatHomologyClass v))) =
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set X)ᶜ) d α.1 c * β.1 v.1 := by
  let P := TopPair.ofSubset (T : Set Y)ᶜ
  let C := rightRelativeCrossHomologyPositive X P d q hd hpos c hc
    ((((relativeChainFunctor ℚ).obj P).sc (q + 1)).moduleCatHomologyClass v)
  let γ := relativeExternalCup X Y S T d (q + 1)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) d α)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) (q + 1) β)
  have hn := relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ (d + (q + 1))
    (relativeExternalSupportPair X Y S T) γ C
  have hγ := relativeExternalCup_support_pullback_cycle X Y S T d (q + 1) α β
  have he := rightRelativeProjectionCupCycle_cross_evaluation X P d q hd hpos c hc
    (relativeDualCycleToAbsolute (TopPair.ofSubset (S : Set X)ᶜ) d α) β v
  exact hn.symm.trans ((congrArg
    (fun a => relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + (q + 1)) a C)
      hγ).trans he)

end HodgeLean.Foundations.Motives
