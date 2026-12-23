module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomology

@[expose] public section

/-! # Actual absolute slant under original universal coefficients
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Slant on the original absolute cohomology groups, dual to the actual
homology cross product with the specified original even cycle.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
def absoluteSlantPositive (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    Cohomology ℚ (TopCat.of (X × Y)) (d + (q + 1)) →ₗ[ℚ] Cohomology ℚ Y (q + 1) :=
  (cohomologyEquivDualHomology ℚ Y (q + 1)).symm.toLinearMap.comp
    ((absoluteCrossHomologyPositive X Y d q hd hpos c hc).dualMap.comp
      (cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) (d + (q + 1))).toLinearMap)

/-- The actual absolute slant evaluates on the original actual cross class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
theorem absoluteSlantPositive_evaluation (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : Cohomology ℚ (TopCat.of (X × Y)) (d + (q + 1)))
    (v : Homology ℚ Y (q + 1)) :
    cohomologyEquivDualHomology ℚ Y (q + 1) (absoluteSlantPositive X Y d q hd hpos c hc β) v =
      cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) (d + (q + 1)) β
        (absoluteCrossHomologyPositive X Y d q hd hpos c hc v) := by
  simp [absoluteSlantPositive]

end HodgeLean.Foundations.Motives
