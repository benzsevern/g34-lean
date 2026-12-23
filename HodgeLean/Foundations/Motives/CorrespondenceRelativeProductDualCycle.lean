module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCupSmallEvaluation

@[expose] public section

/-! # Actual dual cycles under the relative product inverse -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse relative product cohomology comparison is the class of the
actual Alexander--Whitney pullback cycle. -/
theorem rightRelativeProductTensorCohomologyEquiv_symm_cycle
    (X : TopCat.{0}) (P : TopPair.{0}) (n : ℕ)
    (θ : LinearMap.ker ((rightRelativeTensorChains X P).sc n).f.hom.dualMap) :
    (rightRelativeProductTensorCohomologyEquiv X P n).symm
      (((rightRelativeTensorChains X P).sc n).linearDual.moduleCatHomologyClass θ) =
    relativeCupDualClass ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n
      (ShortComplex.moduleCatCycleMap
        (ShortComplex.linearDualMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
            (rightRelativeAlexanderWhitney X P))) θ) := by
  let e := rightRelativeProductTensorHomotopyEquiv X P
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)) n)).toLinearEquiv
  let F := ShortComplex.linearDualMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
      (rightRelativeAlexanderWhitney X P))
  change E.symm ((rationalDualCohomologyHomotopyEquiv e n).symm _) =
    E.symm ((((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc n).linearDual.moduleCatHomologyClass
      (ShortComplex.moduleCatCycleMap F θ))
  apply congrArg E.symm
  rw [rationalDualCohomologyHomotopyEquiv_symm]
  change (rationalDualCohomologyHomotopyEquiv e.symm n).toLinearMap _ = _
  rw [rationalDualCohomologyHomotopyEquiv_map]
  exact ShortComplex.moduleCatHomologyClass_naturality F θ

end HodgeLean.Foundations.Motives
