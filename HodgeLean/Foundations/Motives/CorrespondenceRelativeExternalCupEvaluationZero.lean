module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCupComparison
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossDegreeZero

@[expose] public section

/-! # Original supported external cups on terminal relative crosses
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The supported external cup evaluates the actual support-restricted cross
by the original factor evaluations, with its scalar and support map retained.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem relativeExternalCup_cross_zero_evaluation
    (X Y : TopCat.{0}) (S : Closeds X) (T : Closeds Y) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (α : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)).sc d).f.hom.dualMap)
    (β : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc 0).f.hom.dualMap)
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc 0).g.hom) :
    relativeCohomologyEquivDualHomology ℚ _ (d + 0)
      (relativeExternalCup X Y S T d 0
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) d α)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) 0 β))
      (relativeHomologyMap ℚ (d + 0) (relativeExternalSupportPair X Y S T)
        (rightRelativeCrossHomologyDegreeZero X (TopPair.ofSubset (T : Set Y)ᶜ) d hd hpos c hc
          ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc 0).moduleCatHomologyClass v))) =
      relativeCochainToAbsolute ℚ (TopPair.ofSubset (S : Set X)ᶜ) d α.1 c * β.1 v.1 := by
  let P := TopPair.ofSubset (T : Set Y)ᶜ
  let C := rightRelativeCrossHomologyDegreeZero X P d hd hpos c hc
    ((((relativeChainFunctor ℚ).obj P).sc 0).moduleCatHomologyClass v)
  let γ := relativeExternalCup X Y S T d 0
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set X)ᶜ)) d α)
    (relativeCupDualClass ((relativeChainFunctor ℚ).obj P) 0 β)
  have hn := relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ (d + 0)
    (relativeExternalSupportPair X Y S T) γ C
  have hγ := relativeExternalCup_support_pullback_cycle X Y S T d 0 α β
  have he := rightRelativeProjectionCupCycle_cross_degree_zero_evaluation X P d hd hpos c hc
    (relativeDualCycleToAbsolute (TopPair.ofSubset (S : Set X)ᶜ) d α) β v
  exact hn.symm.trans ((congrArg
    (fun a => relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + 0) a C)
      hγ).trans he)

example := @relativeExternalCup_cross_zero_evaluation

end HodgeLean.Foundations.Motives
