module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossCycleClassZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductCohomology

@[expose] public section

/-! # Actual relative tensor evaluations in terminal input degree
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original relative zero-input cross evaluates through its original
tensor comparison on its original specified tensor cycle.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem rightRelativeCrossHomologyZero_evaluation_tensor
    (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) ((p + 1) + 0))
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc 0).g.hom) :
    relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) ((p + 1) + 0) β
        (rightRelativeCrossHomologyZero X P p hd c hc
          ((((relativeChainFunctor ℚ).obj P).sc 0).moduleCatHomologyClass v)) =
      ((rightRelativeTensorChains X P).sc ((p + 1) + 0)).linearDualHomologyEquiv
        (rightRelativeProductTensorCohomologyEquiv X P ((p + 1) + 0) β)
        (((rightRelativeTensorChains X P).sc ((p + 1) + 0)).moduleCatHomologyClass
          (fixedLeftRelativeTensorCycleZero X P p c hc v)) := by
  rw [rightRelativeCrossHomologyZero_cycle]
  exact (rightRelativeProductTensorCohomology_evaluation X P ((p + 1) + 0) β _).symm

example := @rightRelativeCrossHomologyZero_evaluation_tensor

end HodgeLean.Foundations.Motives
