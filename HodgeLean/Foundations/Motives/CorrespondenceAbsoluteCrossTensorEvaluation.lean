module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossCycleClass
public import HodgeLean.Foundations.Motives.CorrespondenceProductTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceShortCochainEvaluation

@[expose] public section

/-! # Actual cross-class evaluation in the original product tensor comparison
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation on the actual absolute cross class is evaluation of the
original product-tensor cohomology class on its actual tensor cycle.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, Eilenberg--Zilber pairing. -/
theorem absoluteCrossHomologyPositive_evaluation_tensor (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : ((rationalChains (TopCat.of (X × Y))).sc (d + (q + 1))).linearDual.homology)
    (v : LinearMap.ker ((rationalChains Y).sc (q + 1)).g.hom) :
    cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) (d + (q + 1))
        (cochainCohomologyEquiv ℚ (TopCat.of (X × Y)) (d + (q + 1)) β)
        (absoluteCrossHomologyPositive X Y d q hd hpos c hc
          (((rationalChains Y).sc (q + 1)).moduleCatHomologyClass v)) =
      ((rationalTensorChains X Y).sc (d + (q + 1))).linearDualHomologyEquiv
        (rationalProductTensorCohomologyEquiv X Y (d + (q + 1)) β)
        (((rationalTensorChains X Y).sc (d + (q + 1))).moduleCatHomologyClass
          (fixedLeftTensorCyclePositive X Y d q hd hpos c hc v)) := by
  rw [cohomologyEvaluation_shortCochain, absoluteCrossHomologyPositive_cycle]
  exact (productTensorCohomology_evaluation X Y (d + (q + 1)) β _).symm

end HodgeLean.Foundations.Motives
