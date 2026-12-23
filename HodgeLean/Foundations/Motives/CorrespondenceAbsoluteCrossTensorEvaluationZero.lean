module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossCycleClassZero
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
theorem absoluteCrossHomologyZero_evaluation_tensor (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (β : ((rationalChains (TopCat.of (X × Y))).sc ((p + 1) + 0)).linearDual.homology)
    (v : LinearMap.ker ((rationalChains Y).sc 0).g.hom) :
    cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0)
        (cochainCohomologyEquiv ℚ (TopCat.of (X × Y)) ((p + 1) + 0) β)
        (absoluteCrossHomologyZero X Y p hd c hc
          (((rationalChains Y).sc 0).moduleCatHomologyClass v)) =
      ((rationalTensorChains X Y).sc ((p + 1) + 0)).linearDualHomologyEquiv
        (rationalProductTensorCohomologyEquiv X Y ((p + 1) + 0) β)
        (((rationalTensorChains X Y).sc ((p + 1) + 0)).moduleCatHomologyClass
          (fixedLeftTensorCycleZero X Y p c hc v)) := by
  rw [cohomologyEvaluation_shortCochain, absoluteCrossHomologyZero_cycle]
  exact (productTensorCohomology_evaluation X Y ((p + 1) + 0) β _).symm

end HodgeLean.Foundations.Motives
