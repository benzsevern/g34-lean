module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomologyZero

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
def absoluteSlantZero (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    Cohomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0) →ₗ[ℚ] Cohomology ℚ Y 0 :=
  (cohomologyEquivDualHomology ℚ Y 0).symm.toLinearMap.comp
    ((absoluteCrossHomologyZero X Y p hd c hc).dualMap.comp
      (cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0)).toLinearMap)

/-- The actual absolute slant evaluates on the original actual cross class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
theorem absoluteSlantZero_evaluation (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (β : Cohomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0))
    (v : Homology ℚ Y 0) :
    cohomologyEquivDualHomology ℚ Y 0 (absoluteSlantZero X Y p hd c hc β) v =
      cohomologyEquivDualHomology ℚ (TopCat.of (X × Y)) ((p + 1) + 0) β
        (absoluteCrossHomologyZero X Y p hd c hc v) := by
  simp [absoluteSlantZero]

end HodgeLean.Foundations.Motives
