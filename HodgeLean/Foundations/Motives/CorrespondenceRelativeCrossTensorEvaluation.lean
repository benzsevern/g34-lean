module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossCycleClass
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductCohomology

@[expose] public section

/-! # Original relative cross evaluation on actual fixed-left tensor cycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original relative cohomology class evaluates on the original relative
cross class by its actual tensor comparison and actual fixed-left tensor cycle.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative cross evaluation. -/
theorem rightRelativeCrossHomologyPositive_evaluation_tensor
    (X : TopCat.{0}) (P : TopPair.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) (d + (q + 1)))
    (v : LinearMap.ker (((relativeChainFunctor ℚ).obj P).sc (q + 1)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + (q + 1)) β
        (rightRelativeCrossHomologyPositive X P d q hd hpos c hc
          ((((relativeChainFunctor ℚ).obj P).sc (q + 1)).moduleCatHomologyClass v)) =
      ((rightRelativeTensorChains X P).sc (d + (q + 1))).linearDualHomologyEquiv
        (rightRelativeProductTensorCohomologyEquiv X P (d + (q + 1)) β)
        (((rightRelativeTensorChains X P).sc (d + (q + 1))).moduleCatHomologyClass
          (fixedLeftRelativeTensorCyclePositive X P d q hd hpos c hc v)) := by
  rw [rightRelativeCrossHomologyPositive_cycle]
  exact (rightRelativeProductTensorCohomology_evaluation X P (d + (q + 1)) β _).symm

end HodgeLean.Foundations.Motives
